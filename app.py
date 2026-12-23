import os
import io
import json
import sqlite3
import hashlib
import random
import math
import itertools
from datetime import datetime, timezone
from collections import Counter

import pandas as pd
import streamlit as st
from PIL import Image, ImageDraw
from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4, landscape
from reportlab.lib.utils import ImageReader

st.set_page_config(page_title="Gerador Filtrado - Mega-Sena", layout="wide")

# ===================== CONFIGURAÇÃO DO BANCO / AUDITORIA IMUTÁVEL =====================
DB_DIR = os.environ.get("DATA_DIR", "data")
os.makedirs(DB_DIR, exist_ok=True)
DB_PATH = os.path.join(DB_DIR, "auditoria_geracoes.db")


def init_db()

ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "")


def verificar_integridade_chain() -> tuple:
    """
    Recalcula todos os hashes da tabela geracoes em ordem crescente de ID
    para provar se algum registro foi alterado ou apagado.
    Retorna (ok: bool, total: int, erros: list[str], registros: list[dict]).
    """
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    cur = conn.cursor()
    cur.execute("""
        SELECT id, timestamp_utc, client_ip, qtd_jogos, qtd_dezenas,
               apostas_json, filtros_json, prev_hash, record_hash
        FROM geracoes
        ORDER BY id ASC
    """)
    rows = cur.fetchall()
    conn.close()

    esperado_prev = "0" * 64
    erros = []
    registros = []

    for r in rows:
        payload = f"{r['timestamp_utc']}|{r['client_ip']}|{r['apostas_json']}|{r['filtros_json']}|{r['prev_hash']}"
        hash_calc = hashlib.sha256(payload.encode("utf-8")).hexdigest()

        integ_prev = (r["prev_hash"] == esperado_prev)
        integ_hash = (r["record_hash"] == hash_calc)

        if not integ_prev:
            erros.append(f"ID #{r['id']}: prev_hash quebrado (esperado {esperado_prev[:12]}..., encontrado {r['prev_hash'][:12]}...).")
        if not integ_hash:
            erros.append(f"ID #{r['id']}: record_hash adulterado (recalculado {hash_calc[:12]}..., gravado {r['record_hash'][:12]}...).")

        esperado_prev = r["record_hash"]
        registros.append({
            "id": r["id"],
            "timestamp_utc": r["timestamp_utc"],
            "client_ip": r["client_ip"],
            "qtd_jogos": r["qtd_jogos"],
            "qtd_dezenas": r["qtd_dezenas"],
            "apostas_json": r["apostas_json"],
            "filtros_json": r["filtros_json"],
            "prev_hash": r["prev_hash"],
            "record_hash": r["record_hash"],
            "integro": integ_prev and integ_hash,
        })

    return (len(erros) == 0), len(rows), erros, registros
:
    conn = sqlite3.connect(DB_PATH)
    cur = conn.cursor()
    cur.execute("""
        CREATE TABLE IF NOT EXISTS geracoes (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            timestamp_utc TEXT NOT NULL,
            client_ip TEXT NOT NULL,
            qtd_jogos INTEGER NOT NULL,
            qtd_dezenas INTEGER NOT NULL,
            apostas_json TEXT NOT NULL,
            filtros_json TEXT NOT NULL,
            prev_hash TEXT NOT NULL,
            record_hash TEXT NOT NULL UNIQUE
        )
    """)
    conn.commit()
    conn.close()


def get_last_hash() -> str:
    conn = sqlite3.connect(DB_PATH)
    cur = conn.cursor()
    cur.execute("SELECT record_hash FROM geracoes ORDER BY id DESC LIMIT 1")
    row = cur.fetchone()
    conn.close()
    return row[0] if row else ("0" * 64)


def registrar_geracao(client_ip: str, qtd_jogos: int, qtd_dezenas: int, apostas: list, cfg_publica: dict) -> dict:
    """
    Salva a geração em SQLite encadeado por hash (hash chain estilo blockchain):
    record_hash = SHA256(timestamp_utc | client_ip | apostas_json | filtros_json | prev_hash)
    """
    ts_utc = datetime.now(timezone.utc).isoformat()
    apostas_json = json.dumps(apostas, ensure_ascii=False, separators=(",", ":"))
    filtros_json = json.dumps(cfg_publica, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    prev_hash = get_last_hash()

    payload = f"{ts_utc}|{client_ip}|{apostas_json}|{filtros_json}|{prev_hash}"
    record_hash = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    conn = sqlite3.connect(DB_PATH)
    cur = conn.cursor()
    cur.execute("""
        INSERT INTO geracoes (timestamp_utc, client_ip, qtd_jogos, qtd_dezenas, apostas_json, filtros_json, prev_hash, record_hash)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?)
    """, (ts_utc, client_ip, qtd_jogos, qtd_dezenas, apostas_json, filtros_json, prev_hash, record_hash))
    gen_id = cur.lastrowid
    conn.commit()
    conn.close()

    return {
        "id": gen_id,
        "timestamp_utc": ts_utc,
        "client_ip": client_ip,
        "prev_hash": prev_hash,
        "record_hash": record_hash,
    }


def get_client_ip() -> str:
    """
    Captura o IP real do cliente atrás de proxy reverso (Traefik/EasyPanel/Cloudflare).
    Requer Streamlit >= 1.37 para st.context.headers, com fallback seguro para versões antigas.
    """
    try:
        headers = st.context.headers
        for header in ("X-Forwarded-For", "X-Real-Ip", "Cf-Connecting-Ip"):
            val = headers.get(header) or headers.get(header.lower())
            if val:
                return val.split(",")[0].strip()
    except Exception:
        pass
    return "IP não disponível (ambiente local ou Streamlit antigo)"


init_db()

# ===================== CONSTANTES MATEMÁTICAS =====================
PRIMOS = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59}
FIBONACCI = {1, 2, 3, 5, 8, 13, 21, 34, 55}
QUADRADOS = {1, 4, 9, 16, 25, 36, 49}
GEMEOS = {11, 22, 33, 44, 55}
MOLDURA = set(range(1, 11)) | set(range(51, 61)) | {11, 21, 31, 41, 20, 30, 40, 50}

VALORES_APOSTAS = {
    6: 6.00, 7: 42.00, 8: 168.00, 9: 504.00, 10: 1260.00,
    11: 2772.00, 12: 5544.00, 13: 10296.00, 14: 18018.00, 15: 30030.00,
    16: 48048.00, 17: 74256.00, 18: 111384.00, 19: 162792.00, 20: 232560.00,
}


def fmt_brl(valor: float) -> str:
    return f"R$ {valor:,.2f}".replace(",", "X").replace(".", ",").replace("X", ".")


# ===================== MODAL / POPUP DE GRATIDÃO =====================
PIX_CHAVE = os.environ.get("PIX_CHAVE", "SUA-CHAVE-PIX-AQUI")
TEXTO_GRATIDAO = """
Este sistema foi feito com carinho, dedicação e muitas horas de estudo para ser **100% gratuito** para você.

A gente sabe que loteria é um sonho compartilhado: se um dia um desses números gerados aqui transformar a sua vida — **pagando um prêmio que mude a sua história e a da sua família** — e isso **tocar no seu coração**, lembre-se de quem preparou esta ferramenta com tanto cuidado para te ajudar a chegar lá.

Uma gratificação espontânea, no valor que o seu coração mandar, mantém este projeto vivo e nos permite continuar ajudando muitas outras pessoas.

**Que a sorte esteja ao seu lado!** 🍀
"""


def exibir_popup_gratidao():
    if hasattr(st, "dialog"):
        @st.dialog("❤️ Uma mensagem especial antes de começar")
        def _modal():
            st.markdown(TEXTO_GRATIDAO)
            st.info(f"**Chave PIX (apoio espontâneo):** `{PIX_CHAVE}`")
            if st.button("Entendi, vamos gerar meus jogos! 🍀"):
                st.session_state["popup_visto"] = True
                st.rerun()
        _modal()
    else:
        with st.expander("❤️ Uma mensagem especial (100% gratuito)", expanded=True):
            st.markdown(TEXTO_GRATIDAO)
            st.info(f"**Chave PIX (apoio espontâneo):** `{PIX_CHAVE}`")
            if st.button("Fechar mensagem"):
                st.session_state["popup_visto"] = True


if "popup_visto" not in st.session_state:
    st.session_state["popup_visto"] = False

if not st.session_state["popup_visto"]:
    exibir_popup_gratidao()


# ===================== GERAÇÃO DO VOLANTE (CANHOTO.PNG) =====================
def gerar_volante_preenchido(jogos_3, caminho_img="canhoto.png"):
    img = Image.open(caminho_img).convert("RGB")
    draw = ImageDraw.Draw(img)
    w, h = img.size

    # Coordenadas ajustadas (incluindo correção fina das 2 primeiras colunas)
    col_x = [0.138, 0.217, 0.296, 0.376, 0.458, 0.540, 0.622, 0.704, 0.786, 0.868]
    larg_box = w * 0.052
    alt_box = h * 0.015

    quadros_y = [0.268, 0.405, 0.542]
    passo_y = 0.0190

    for q_idx, jogo in enumerate(jogos_3[:3]):
        y_base = quadros_y[q_idx]
        for num in jogo:
            linha = (num - 1) // 10
            coluna = (num - 1) % 10
            cx = w * col_x[coluna]
            cy = h * (y_base + linha * passo_y)
            draw.rectangle(
                [cx - larg_box / 2, cy - alt_box / 2, cx + larg_box / 2, cy + alt_box / 2],
                fill=(0, 0, 0)
            )

    qtd = len(jogos_3[0]) if jogos_3 else 6
    if 6 <= qtd <= 15:
        y_qtd = h * 0.685
        x_qtd = w * (0.145 + (qtd - 6) * 0.080)
        draw.rectangle(
            [x_qtd - larg_box / 2, y_qtd - alt_box / 2, x_qtd + larg_box / 2, y_qtd + alt_box / 2],
            fill=(0, 0, 0)
        )

    return img


# ===================== PDF A4 PAISAGEM COM VOLANTES + EXPLICAÇÃO =====================
def gerar_pdf_volantes(imagens_volantes, registro_auditoria=None):
    buf_pdf = io.BytesIO()
    largura_pagina, altura_pagina = landscape(A4)  # 297 x 210 mm
    c = canvas.Canvas(buf_pdf, pagesize=(largura_pagina, altura_pagina))

    por_pagina = 3
    slot_w = largura_pagina / por_pagina

    for p_idx in range(0, len(imagens_volantes), por_pagina):
        lote = imagens_volantes[p_idx:p_idx + por_pagina]

        for i, img_pil in enumerate(lote):
            x_slot = i * slot_w
            w_img, h_img = img_pil.size
            escala = min(slot_w / w_img, altura_pagina / h_img)
            w_draw = w_img * escala
            h_draw = h_img * escala
            x_draw = x_slot + (slot_w - w_draw) / 2
            y_draw = (altura_pagina - h_draw) / 2

            img_buf = io.BytesIO()
            img_pil.save(img_buf, format="PNG")
            img_buf.seek(0)
            c.drawImage(ImageReader(img_buf), x_draw, y_draw, width=w_draw, height=h_draw)

        c.setStrokeColorRGB(0.35, 0.35, 0.35)
        c.setLineWidth(1)
        c.setDash(4, 4)

        for div in range(1, por_pagina):
            x_linha = div * slot_w
            c.line(x_linha, 0, x_linha, altura_pagina)
            c.setFont("ZapfDingbats", 14)
            c.setFillColorRGB(0.2, 0.2, 0.2)
            c.drawCentredString(x_linha, altura_pagina - 16, '"')
            c.drawCentredString(x_linha, 6, '"')

        c.setDash()
        c.showPage()

    # Página final com explicação de impressão e comprovante de geração (hash)
    c.setFont("Helvetica-Bold", 14)
    c.drawString(30, altura_pagina - 40, "Guia de Impressao e Comprovante de Geracao")

    c.setFont("Helvetica", 10)
    linhas_guia = [
        "1. AVISO IMPORTANTE: Este PDF serve apenas como guia visual para conferir ou passar a limpo",
        "   nos volantes oficiais da loterica. O unico comprovante valido da aposta e o bilhete emitido",
        "   pelo terminal da loterica.",
        "2. DICA DE IMPRESSAO: Use papel A4 em modo Paisagem, escala 100% (tamanho real) e recorte",
        "   nas linhas pontilhadas.",
        "3. SOBRE OS FILTROS: Os filtros descartam padroes raros (como tudo par/impar, trincas seguidas,",
        "   excesso de mesmo final ou somas extremas), mantendo as apostas na curva normal.",
        "4. GRATIDAO: Sistema 100% gratuito. Se um premio tocar o seu coracao, apoie via PIX:",
        f"   {PIX_CHAVE}",
    ]
    y = altura_pagina - 70
    for ln in linhas_guia:
        c.drawString(30, y, ln)
        y -= 16

    if registro_auditoria:
        y -= 12
        c.setFont("Helvetica-Bold", 11)
        c.drawString(30, y, "Registro Imutavel de Auditoria (Hash Chain SHA-256)")
        y -= 18
        c.setFont("Courier", 9)
        c.drawString(30, y, f"ID: {registro_auditoria['id']} | Data/Hora UTC: {registro_auditoria['timestamp_utc']}")
        y -= 14
        c.drawString(30, y, f"IP registrado: {registro_auditoria['client_ip']}")
        y -= 14
        c.drawString(30, y, f"Hash anterior: {registro_auditoria['prev_hash']}")
        y -= 14
        c.drawString(30, y, f"Hash atual:    {registro_auditoria['record_hash']}")

    c.showPage()
    c.save()
    buf_pdf.seek(0)
    return buf_pdf.getvalue()


# ===================== LEITURA DA BASE HISTÓRICA =====================
@st.cache_data
def carregar_base_megasena(caminho="Mega-Sena.xlsx"):
    if not os.path.exists(caminho):
        return None
    df = pd.read_excel(caminho)
    df.columns = [str(c).strip() for c in df.columns]
    df["Data_dt"] = pd.to_datetime(df["Data do Sorteio"], dayfirst=True, errors="coerce")
    df["Mes"] = df["Data_dt"].dt.month
    df["Dia_Semana"] = df["Data_dt"].dt.dayofweek

    def get_estacao(data):
        if pd.isna(data):
            return "Indefinida"
        m, d = data.month, data.day
        if (m == 12 and d >= 21) or m in (1, 2) or (m == 3 and d < 20):
            return "Verão"
        if (m == 3 and d >= 20) or m in (4, 5) or (m == 6 and d < 21):
            return "Outono"
        if (m == 6 and d >= 21) or m in (7, 8) or (m == 9 and d < 22):
            return "Inverno"
        return "Primavera"

    df["Estacao"] = df["Data_dt"].apply(get_estacao)
    df["Cidade / UF"] = df["Cidade / UF"].fillna("").astype(str) if "Cidade / UF" in df.columns else ""
    return df


def extrair_estatisticas(df_filtrado):
    colunas_bolas = ["Bola1", "Bola2", "Bola3", "Bola4", "Bola5", "Bola6"]
    contagem = Counter()
    senas_historicas = set()
    for _, row in df_filtrado.iterrows():
        try:
            dezenas = tuple(sorted(int(row[c]) for c in colunas_bolas))
            senas_historicas.add(dezenas)
            contagem.update(dezenas)
        except Exception:
            continue
    return contagem, senas_historicas


# ===================== FUNÇÕES MATEMÁTICAS E GEOMÉTRICAS =====================
def get_linha_coluna(n: int) -> tuple:
    return (n - 1) // 10 + 1, (n - 1) % 10 + 1


def get_quadrante(n: int) -> int:
    lin, col = get_linha_coluna(n)
    if lin <= 3 and col <= 5:
        return 1
    if lin <= 3 and col > 5:
        return 2
    if lin > 3 and col <= 5:
        return 3
    return 4


def max_sequencia_consecutiva(nums: list) -> int:
    if not nums:
        return 0
    max_seq = atual = 1
    for i in range(1, len(nums)):
        if nums[i] == nums[i - 1] + 1:
            atual += 1
            max_seq = max(max_seq, atual)
        else:
            atual = 1
    return max_seq


def analisar_jogo(jogo: list) -> dict:
    s = sorted(jogo)
    n = len(s)
    pares = sum(1 for x in s if x % 2 == 0)
    baixos = sum(1 for x in s if x <= 30)
    soma = sum(s)
    media = soma / n
    desvio_padrao = math.sqrt(sum((x - media) ** 2 for x in s) / n)
    deltas = [s[i + 1] - s[i] for i in range(n - 1)]
    linhas = [get_linha_coluna(x)[0] for x in s]
    colunas = [get_linha_coluna(x)[1] for x in s]
    finais = [x % 10 for x in s]

    return {
        "dezenas": s,
        "pares": pares,
        "impares": n - pares,
        "baixos": baixos,
        "altos": n - baixos,
        "soma": soma,
        "amplitude": s[-1] - s[0],
        "desvio_padrao": round(desvio_padrao, 2),
        "maior_gap": max(deltas),
        "linhas_distintas": len(set(linhas)),
        "colunas_distintas": len(set(colunas)),
        "centro_linha": round(sum(linhas) / n, 2),
        "centro_coluna": round(sum(colunas) / n, 2),
        "quadrantes": len({get_quadrante(x) for x in s}),
        "moldura": sum(1 for x in s if x in MOLDURA),
        "primos": sum(1 for x in s if x in PRIMOS),
        "fibo": sum(1 for x in s if x in FIBONACCI),
        "quadrados": sum(1 for x in s if x in QUADRADOS),
        "gemeos": sum(1 for x in s if x in GEMEOS),
        "mult3": sum(1 for x in s if x % 3 == 0),
        "mult5": sum(1 for x in s if x % 5 == 0),
        "acima_31": sum(1 for x in s if x > 31),
        "soma_digitos": sum(int(d) for x in s for d in f"{x:02d}"),
        "max_mesmo_final": max(finais.count(f) for f in set(finais)),
        "max_seq": max_sequencia_consecutiva(s),
        "qtd_dobradinhas": sum(1 for d in deltas if d == 1),
    }


def verificar_conflitos_fixas(fixas: set, cfg: dict) -> list:
    """Avisa o usuário se as dezenas fixas já violam filtros ativos."""
    if not fixas:
        return []
    avisos = []
    f_list = sorted(fixas)

    if cfg["usar_finais"]:
        finais = [x % 10 for x in f_list]
        max_f = max(finais.count(f) for f in set(finais))
        if max_f > cfg["max_mesmo_final"]:
            avisos.append(f"**Mesmo final:** suas fixas já têm {max_f} números com o mesmo final (limite: {cfg['max_mesmo_final']}).")

    if cfg["usar_mult5"]:
        m5 = sum(1 for x in f_list if x % 5 == 0)
        if m5 > cfg["max_mult5"]:
            avisos.append(f"**Múltiplos de 5:** suas fixas já têm {m5} (limite: {cfg['max_mult5']}).")

    if cfg["usar_par_impar"]:
        p = sum(1 for x in f_list if x % 2 == 0)
        if p > cfg["pares_range"][1]:
            avisos.append(f"**Pares:** suas fixas já têm {p} pares (máximo permitido: {cfg['pares_range'][1]}).")

    if cfg["usar_moldura"]:
        mold = sum(1 for x in f_list if x in MOLDURA)
        if mold > cfg["moldura_range"][1]:
            avisos.append(f"**Moldura:** suas fixas já têm {mold} dezenas na borda (máximo: {cfg['moldura_range'][1]}).")

    if cfg["usar_primos"]:
        pr = sum(1 for x in f_list if x in PRIMOS)
        if pr > cfg["primos_range"][1]:
            avisos.append(f"**Primos:** suas fixas já têm {pr} (máximo: {cfg['primos_range'][1]}).")

    return avisos


def jogo_valido(info: dict, cfg: dict) -> bool:
    if cfg["usar_par_impar"] and not (cfg["pares_range"][0] <= info["pares"] <= cfg["pares_range"][1]):
        return False
    if cfg["usar_baixo_alto"] and not (cfg["baixos_range"][0] <= info["baixos"] <= cfg["baixos_range"][1]):
        return False
    if cfg["usar_soma"] and not (cfg["soma_range"][0] <= info["soma"] <= cfg["soma_range"][1]):
        return False
    if cfg["usar_amplitude"] and not (cfg["amp_range"][0] <= info["amplitude"] <= cfg["amp_range"][1]):
        return False
    if cfg["usar_gap"] and info["maior_gap"] > cfg["max_gap"]:
        return False
    if cfg["usar_desvio"] and not (cfg["desvio_range"][0] <= info["desvio_padrao"] <= cfg["desvio_range"][1]):
        return False
    if cfg["usar_quadrantes"] and info["quadrantes"] not in cfg["quadrantes_permitidos"]:
        return False
    if cfg["usar_linhas_colunas"]:
        if info["linhas_distintas"] < cfg["min_linhas"] or info["colunas_distintas"] < cfg["min_colunas"]:
            return False
    if cfg["usar_centro"]:
        if not (cfg["centro_lin_range"][0] <= info["centro_linha"] <= cfg["centro_lin_range"][1]):
            return False
        if not (cfg["centro_col_range"][0] <= info["centro_coluna"] <= cfg["centro_col_range"][1]):
            return False
    if cfg["usar_moldura"] and not (cfg["moldura_range"][0] <= info["moldura"] <= cfg["moldura_range"][1]):
        return False
    if cfg["usar_consecutivos"]:
        if info["max_seq"] > cfg["max_seq_permitida"]:
            return False
        if cfg["exigir_dobradinha"] and info["qtd_dobradinhas"] < 1:
            return False
    if cfg["usar_finais"] and info["max_mesmo_final"] > cfg["max_mesmo_final"]:
        return False
    if cfg["usar_primos"] and not (cfg["primos_range"][0] <= info["primos"] <= cfg["primos_range"][1]):
        return False
    if cfg["usar_fibo"] and info["fibo"] > cfg["max_fibo"]:
        return False
    if cfg["usar_quadrados"] and info["quadrados"] > cfg["max_quadrados"]:
        return False
    if cfg["usar_gemeos"] and info["gemeos"] > cfg["max_gemeos"]:
        return False
    if cfg["usar_mult3"] and not (cfg["mult3_range"][0] <= info["mult3"] <= cfg["mult3_range"][1]):
        return False
    if cfg["usar_mult5"] and info["mult5"] > cfg["max_mult5"]:
        return False
    if cfg["usar_soma_digitos"] and not (cfg["soma_dig_range"][0] <= info["soma_digitos"] <= cfg["soma_dig_range"][1]):
        return False
    if cfg["usar_anti_rateio"] and info["acima_31"] < cfg["min_acima_31"]:
        return False
    if cfg["ultimo_concurso"] and len(set(info["dezenas"]) & cfg["ultimo_concurso"]) > cfg["max_repetidos_ultimo"]:
        return False
    if cfg["rejeitar_senas_hist"] and cfg["senas_historicas"]:
        for comb6 in itertools.combinations(info["dezenas"], 6):
            if comb6 in cfg["senas_historicas"]:
                return False
    return True


def gerar_apostas(cfg: dict, max_tentativas: int = 250000):
    apostas = []
    infos = []
    uso_numeros = {i: 0 for i in range(1, 61)}
    tentativas = 0

    fixas = sorted(cfg["dezenas_fixas"])
    set_fixas = set(fixas)
    excluidas = set(cfg["dezenas_excluidas"])
    contagem_hist = cfg.get("contagem_hist")

    if cfg.get("restringir_ao_recorte") and contagem_hist:
        universo = [n for n in range(1, 61) if contagem_hist.get(n, 0) > 0]
    else:
        universo = list(range(1, 61))

    pool_base = [n for n in universo if n not in excluidas and n not in set_fixas]
    qtd_sortear = cfg["qtd_dezenas"] - len(fixas)
    if qtd_sortear < 0 or len(pool_base) < qtd_sortear:
        return [], [], 0

    while len(apostas) < cfg["qtd_jogos"] and tentativas < max_tentativas:
        tentativas += 1

        if cfg["priorizar_cobertura"] or (cfg["usar_peso_hist"] and contagem_hist):
            pesos = []
            for n in pool_base:
                peso = 1.0
                if cfg["priorizar_cobertura"]:
                    peso *= 1.0 / (1.0 + uso_numeros[n] * 3.0)
                if cfg["usar_peso_hist"] and contagem_hist:
                    peso *= (1.0 + contagem_hist.get(n, 0))
                pesos.append(peso)

            escolhidas = []
            candidatos = pool_base.copy()
            pesos_c = pesos.copy()
            for _ in range(qtd_sortear):
                n = random.choices(candidatos, weights=pesos_c, k=1)[0]
                idx = candidatos.index(n)
                escolhidas.append(n)
                candidatos.pop(idx)
                pesos_c.pop(idx)
            jogo = sorted(fixas + escolhidas)
        else:
            jogo = sorted(fixas + random.sample(pool_base, qtd_sortear))

        # Compara sobreposição apenas das dezenas NÃO fixas para não travar jogos com fixas
        variaveis = set(jogo) - set_fixas
        if any(len(variaveis & (set(a) - set_fixas)) > cfg["max_sobreposicao"] for a in apostas):
            continue

        if cfg["usar_max_repeticao_global"]:
            if any(uso_numeros[n] >= cfg["max_uso_numero"] for n in variaveis):
                continue

        info = analisar_jogo(jogo)
        if not jogo_valido(info, cfg):
            continue

        apostas.append(jogo)
        infos.append(info)
        for n in jogo:
            uso_numeros[n] += 1

    return apostas, infos, tentativas


def parse_nums(texto: str) -> set:
    if not texto.strip():
        return set()
    nums = set()
    for p in texto.replace(";", ",").replace(" ", ",").split(","):
        if p.strip().isdigit():
            v = int(p.strip())
            if 1 <= v <= 60:
                nums.add(v)
    return nums


# ===================== INTERFACE WEB =====================
st.title("🎯 Gerador Estatístico da Mega-Sena")
st.caption("Ajuste os filtros na barra lateral, analise o histórico e gere combinações otimizadas com auditoria imutável.")

col_top1, col_top2 = st.columns([4, 1])
with col_top2:
    if st.button("❤️ Sobre / Apoiar"):
        exibir_popup_gratidao()

with st.expander("📖 Como funcionam os filtros e a impressão (leia antes de usar)"):
    st.markdown("""
    * **Como os filtros funcionam:** eles descartam combinações raras (como só pares/ímpares, trincas consecutivas, excesso de mesmo final ou somas extremas), concentrando as apostas na curva normal.
    * **Dezenas fixas:** se você fixar números com o mesmo final (ex: `10, 40, 50, 60`), lembre-se de desmarcar *Limitar mesmo final* e *Múltiplos de 5* (o sistema avisa caso haja conflito). A sobreposição máxima e o uso máximo já ignoram as dezenas fixas para não travar.
    * **Impressão:** o PDF sai em A4 paisagem com 3 volantes por folha e linhas de recorte. Ele serve como **guia visual** — o único comprovante válido da aposta é o bilhete emitido pelo terminal da lotérica.
    * **Registro imutável (Hash Chain):** toda geração fica salva no servidor com data/hora UTC, IP de consulta e um hash SHA-256 encadeado com a geração anterior.
    """)

df_hist = carregar_base_megasena("Mega-Sena.xlsx")
contagem_hist = Counter()
senas_historicas = set()

if df_hist is not None:
    st.divider()
    st.subheader("📊 Análise Histórica (Mega-Sena.xlsx)")
    st.caption(f"Total de concursos carregados: {len(df_hist)}")

    col_f1, col_f2, col_f3, col_f4 = st.columns(4)
    with col_f1:
        meses_nomes = {
            0: "Todos", 1: "Janeiro", 2: "Fevereiro", 3: "Março", 4: "Abril",
            5: "Maio", 6: "Junho", 7: "Julho", 8: "Agosto", 9: "Setembro",
            10: "Outubro", 11: "Novembro", 12: "Dezembro"
        }
        mes_sel = st.selectbox("Filtrar por Mês", list(meses_nomes.keys()), format_func=lambda x: meses_nomes[x])
    with col_f2:
        estacao_sel = st.selectbox("Filtrar por Estação", ["Todas", "Verão", "Outono", "Inverno", "Primavera"])
    with col_f3:
        dias_nomes = {-1: "Todos", 0: "Segunda", 1: "Terça", 2: "Quarta", 3: "Quinta", 4: "Sexta", 5: "Sábado", 6: "Domingo"}
        dia_sel = st.selectbox("Dia da Semana", list(dias_nomes.keys()), format_func=lambda x: dias_nomes[x])
    with col_f4:
        uf_sel = st.text_input("Filtrar por UF (ex: MG, SP)", "").strip().upper()

    df_sub = df_hist.copy()
    if mes_sel != 0:
        df_sub = df_sub[df_sub["Mes"] == mes_sel]
    if estacao_sel != "Todas":
        df_sub = df_sub[df_sub["Estacao"] == estacao_sel]
    if dia_sel != -1:
        df_sub = df_sub[df_sub["Dia_Semana"] == dia_sel]
    if uf_sel:
        df_sub = df_sub[df_sub["Cidade / UF"].str.upper().str.contains(uf_sel, na=False)]

    st.write(f"**Concursos nesse recorte:** {len(df_sub)}")
    _, senas_historicas = extrair_estatisticas(df_hist)
    if len(df_sub) > 0:
        contagem_hist, _ = extrair_estatisticas(df_sub)
        c_top, c_bot = st.columns(2)
        with c_top:
            st.write("🔥 **10 dezenas que MAIS saíram nesse recorte:**")
            st.dataframe(pd.DataFrame(contagem_hist.most_common(10), columns=["Dezena", "Frequência"]), use_container_width=True, hide_index=True)
        with c_bot:
            st.write("❄️ **10 dezenas que MENOS saíram nesse recorte:**")
            st.dataframe(pd.DataFrame(contagem_hist.most_common()[-10:], columns=["Dezena", "Frequência"]), use_container_width=True, hide_index=True)
else:
    st.info("Coloque o arquivo `Mega-Sena.xlsx` na mesma pasta do `app.py` para ativar a análise histórica.")

st.divider()

# ===================== BARRA LATERAL (FILTROS COM TOOLTIPS) =====================
with st.sidebar:
    st.header("⚙️ Configuração Geral")
    qtd_jogos = st.number_input("Quantidade de apostas", min_value=1, max_value=50, value=9, help="Quantos jogos diferentes serão gerados.")
    qtd_dezenas = st.slider("Dezenas por aposta", min_value=6, max_value=20, value=7, help="Quantidade de números marcados em cada jogo.")

    valor_unit_prev = VALORES_APOSTAS.get(qtd_dezenas, 0.0)
    st.info(f"**Investimento estimado:** {fmt_brl(valor_unit_prev * int(qtd_jogos))}\n\n({int(qtd_jogos)} × {fmt_brl(valor_unit_prev)})")
    seed_opcional = st.text_input("Seed (opcional)", value="", help="Informe um texto ou número fixo se quiser reproduzir exatamente o mesmo resultado.")

    with st.expander("🚫 Fixas / Excluídas / Último Concurso"):
        txt_fixas = st.text_input("Dezenas fixas (ex: 10, 33)", value="", help="Dezenas obrigatórias em todas as apostas geradas.")
        txt_excluidas = st.text_input("Dezenas excluídas (ex: 01, 02)", value="", help="Dezenas que nunca entrarão nas apostas.")
        txt_ultimo = st.text_input("Último concurso (ex: 04,12,23,35,44,58)", value="", help="Dezenas sorteadas no concurso anterior.")
        max_repetidos_ultimo = st.slider("Máx. repetidas do último", 0, 6, 1, help="Limite de números do último concurso que podem se repetir.")

    st.divider()
    st.header("0. Filtros Históricos")
    rejeitar_senas_hist = st.checkbox("Rejeitar Senas já sorteadas", value=(df_hist is not None), disabled=(df_hist is None), help="Descarta qualquer jogo que contenha 6 dezenas iguais a algum concurso já sorteado.")
    usar_peso_hist = st.checkbox("Usar frequência do recorte como peso", value=False, disabled=(df_hist is None or len(contagem_hist) == 0), help="Dá mais chance às dezenas que mais saíram no recorte escolhido no topo.")
    restringir_ao_recorte = st.checkbox("Restringir APENAS às dezenas do recorte", value=False, disabled=(df_hist is None or len(contagem_hist) == 0), help="Ignora dezenas que nunca saíram no recorte selecionado.")

    st.divider()
    st.header("1. Equilíbrio e Soma")
    usar_par_impar = st.checkbox("Filtrar Pares", value=True, help="Equilibra a quantidade de números pares e ímpares.")
    pares_range = st.slider("Qtd. de pares", 0, qtd_dezenas, (min(3, qtd_dezenas), min(4, qtd_dezenas)), disabled=not usar_par_impar)

    usar_baixo_alto = st.checkbox("Filtrar Baixos (01–30)", value=True, help="Equilibra dezenas baixas (01–30) com altas (31–60).")
    baixos_range = st.slider("Qtd. de baixos", 0, qtd_dezenas, (min(3, qtd_dezenas), min(4, qtd_dezenas)), disabled=not usar_baixo_alto)

    usar_soma = st.checkbox("Filtrar Soma Total", value=True, help="Exige que a soma das dezenas do jogo fique dentro da faixa (curva normal).")
    soma_range = st.slider("Faixa da soma", 21, 1000, (175, 260), disabled=not usar_soma)

    usar_soma_digitos = st.checkbox("Filtrar Soma dos Dígitos", value=True, help="Soma todos os algarismos individuais (ex: 12 = 1+2 = 3).")
    soma_dig_range = st.slider("Faixa soma dos dígitos", 10, 180, (32, 62), disabled=not usar_soma_digitos)

    st.divider()
    st.header("2. Geometria do Volante")
    usar_quadrantes = st.checkbox("Filtrar Quadrantes", value=True, help="Divide o volante 6×10 em 4 cantos e exige distribuição entre eles.")
    quadrantes_permitidos = st.multiselect("Quadrantes permitidos", [1, 2, 3, 4], default=[3, 4], disabled=not usar_quadrantes)

    usar_linhas_colunas = st.checkbox("Filtrar Linhas e Colunas", value=True, help="Evita concentrar o jogo em poucas linhas horizontais ou colunas verticais.")
    min_linhas = st.slider("Mín. linhas distintas", 1, 6, 4, disabled=not usar_linhas_colunas)
    min_colunas = st.slider("Mín. colunas distintas", 1, 10, 5, disabled=not usar_linhas_colunas)

    usar_centro = st.checkbox("Filtrar Centro de Massa", value=True, help="Posição média das dezenas no volante (evita jogos colados em uma borda só).")
    centro_lin_range = st.slider("Centro da Linha (1–6)", 1.0, 6.0, (2.5, 4.5), 0.1, disabled=not usar_centro)
    centro_col_range = st.slider("Centro da Coluna (1–10)", 1.0, 10.0, (4.0, 7.0), 0.1, disabled=not usar_centro)

    usar_moldura = st.checkbox("Filtrar Moldura (borda)", value=True, help="Limita quantos números caem na borda externa do cartão.")
    moldura_range = st.slider("Qtd. na moldura", 0, qtd_dezenas, (min(2, qtd_dezenas), min(4, qtd_dezenas)), disabled=not usar_moldura)

    st.divider()
    st.header("3. Aritmética e Sequências")
    usar_consecutivos = st.checkbox("Filtrar Consecutivos", value=True, help="Controla sequências seguidas (2 permite dobradinhas como 23-24, mas bloqueia trincas).")
    max_seq_permitida = st.slider("Máx. sequência seguida", 1, 6, 2, disabled=not usar_consecutivos)
    exigir_dobradinha = st.checkbox("Exigir pelo menos 1 dobradinha", value=False, disabled=not usar_consecutivos)

    usar_amplitude = st.checkbox("Filtrar Amplitude (Máx - Mín)", value=True, help="Diferença entre a maior e a menor dezena do jogo.")
    amp_range = st.slider("Faixa de amplitude", 10, 59, (35, 56), disabled=not usar_amplitude)

    usar_gap = st.checkbox("Filtrar Maior Gap (Delta)", value=True, help="Maior distância permitida entre duas dezenas vizinhas em ordem crescente.")
    max_gap = st.slider("Maior distância consecutiva", 5, 45, 25, disabled=not usar_gap)

    usar_desvio = st.checkbox("Filtrar Desvio Padrão", value=True, help="Mede a dispersão das dezenas do jogo.")
    desvio_range = st.slider("Faixa do desvio padrão", 5.0, 28.0, (12.0, 21.0), 0.5, disabled=not usar_desvio)

    usar_finais = st.checkbox("Limitar mesmo final (terminação)", value=True, help="Evita excesso de números com o mesmo último dígito (ex: 10, 40, 50, 60).")
    max_mesmo_final = st.slider("Máx. com mesmo final", 1, 6, 2, disabled=not usar_finais)

    st.divider()
    st.header("4. Teoria dos Números")
    usar_primos = st.checkbox("Filtrar Primos", value=True, help="Primos de 1 a 60: 02,03,05,07,11,13,17,19,23,29,31,37,41,43,47,53,59.")
    primos_range = st.slider("Qtd. de primos", 0, qtd_dezenas, (min(1, qtd_dezenas), min(3, qtd_dezenas)), disabled=not usar_primos)

    usar_fibo = st.checkbox("Limitar Fibonacci", value=True, help="Fibonacci até 60: 01,02,03,05,08,13,21,34,55.")
    max_fibo = st.slider("Máx. Fibonacci", 0, 6, 2, disabled=not usar_fibo)

    usar_quadrados = st.checkbox("Limitar Quadrados Perfeitos", value=True, help="Quadrados perfeitos até 60: 01,04,09,16,25,36,49.")
    max_quadrados = st.slider("Máx. quadrados perfeitos", 0, 6, 2, disabled=not usar_quadrados)

    usar_gemeos = st.checkbox("Limitar Gêmeos", value=True, help="Dezenas com algarismos iguais: 11, 22, 33, 44, 55.")
    max_gemeos = st.slider("Máx. gêmeos", 0, 5, 1, disabled=not usar_gemeos)

    usar_mult3 = st.checkbox("Filtrar Múltiplos de 3", value=True, help="Controla quantos múltiplos de 3 entram no jogo.")
    mult3_range = st.slider("Qtd. múltiplos de 3", 0, qtd_dezenas, (min(1, qtd_dezenas), min(3, qtd_dezenas)), disabled=not usar_mult3)

    usar_mult5 = st.checkbox("Limitar Múltiplos de 5", value=True, help="Controla quantos múltiplos de 5 (finais 0 e 5) entram no jogo.")
    max_mult5 = st.slider("Máx. múltiplos de 5", 0, 6, 2, disabled=not usar_mult5)

    st.divider()
    st.header("5. Anti-Rateio & Cobertura")
    usar_anti_rateio = st.checkbox("Evitar excesso de datas (01–31)", value=True, help="Ajuda a reduzir rateio exigindo números maiores que 31.")
    min_acima_31 = st.slider("Mín. dezenas > 31", 0, qtd_dezenas, min(3, qtd_dezenas), disabled=not usar_anti_rateio)

    priorizar_cobertura = st.checkbox("Priorizar cobertura do volante", value=True, help="Prioriza dezenas ainda não usadas para espalhar melhor os jogos.")
    max_sobreposicao = st.slider("Sobreposição máx. (não fixas)", 0, max(0, qtd_dezenas - 1), min(2, max(0, qtd_dezenas - 1)), help="Máximo de dezenas variáveis iguais entre duas apostas.")
    usar_max_repeticao_global = st.checkbox("Limitar uso máx. (não fixas)", value=True, help="Limita quantas vezes uma dezena variável pode aparecer no total das apostas.")
    max_uso_numero = st.slider("Máx. vezes por dezena variável", 1, max(1, int(qtd_jogos)), min(2, max(1, int(qtd_jogos))), disabled=not usar_max_repeticao_global)


fixas_set = parse_nums(txt_fixas)
cfg = {
    "qtd_jogos": int(qtd_jogos),
    "qtd_dezenas": int(qtd_dezenas),
    "dezenas_fixas": fixas_set,
    "dezenas_excluidas": parse_nums(txt_excluidas),
    "ultimo_concurso": parse_nums(txt_ultimo),
    "max_repetidos_ultimo": max_repetidos_ultimo,
    "rejeitar_senas_hist": rejeitar_senas_hist,
    "senas_historicas": senas_historicas,
    "usar_peso_hist": usar_peso_hist,
    "restringir_ao_recorte": restringir_ao_recorte,
    "contagem_hist": contagem_hist,
    "usar_par_impar": usar_par_impar, "pares_range": pares_range,
    "usar_baixo_alto": usar_baixo_alto, "baixos_range": baixos_range,
    "usar_soma": usar_soma, "soma_range": soma_range,
    "usar_soma_digitos": usar_soma_digitos, "soma_dig_range": soma_dig_range,
    "usar_quadrantes": usar_quadrantes, "quadrantes_permitidos": quadrantes_permitidos,
    "usar_linhas_colunas": usar_linhas_colunas, "min_linhas": min_linhas, "min_colunas": min_colunas,
    "usar_centro": usar_centro, "centro_lin_range": centro_lin_range, "centro_col_range": centro_col_range,
    "usar_moldura": usar_moldura, "moldura_range": moldura_range,
    "usar_consecutivos": usar_consecutivos, "max_seq_permitida": max_seq_permitida, "exigir_dobradinha": exigir_dobradinha,
    "usar_amplitude": usar_amplitude, "amp_range": amp_range,
    "usar_gap": usar_gap, "max_gap": max_gap,
    "usar_desvio": usar_desvio, "desvio_range": desvio_range,
    "usar_finais": usar_finais, "max_mesmo_final": max_mesmo_final,
    "usar_primos": usar_primos, "primos_range": primos_range,
    "usar_fibo": usar_fibo, "max_fibo": max_fibo,
    "usar_quadrados": usar_quadrados, "max_quadrados": max_quadrados,
    "usar_gemeos": usar_gemeos, "max_gemeos": max_gemeos,
    "usar_mult3": usar_mult3, "mult3_range": mult3_range,
    "usar_mult5": usar_mult5, "max_mult5": max_mult5,
    "usar_anti_rateio": usar_anti_rateio, "min_acima_31": min_acima_31,
    "priorizar_cobertura": priorizar_cobertura,
    "max_sobreposicao": max_sobreposicao,
    "usar_max_repeticao_global": usar_max_repeticao_global,
    "max_uso_numero": max_uso_numero,
}

# Aviso preventivo se as dezenas fixas conflitarem com filtros ativos
conflitos = verificar_conflitos_fixas(fixas_set, cfg)
if conflitos:
    st.warning("⚠️ **Conflito detectado nas suas dezenas fixas:**\n\n" + "\n".join(f"- {c}" for c in conflitos))

if st.button("🚀 Gerar Apostas Otimizadas", type="primary"):
    if seed_opcional.strip():
        random.seed(seed_opcional.strip())

    with st.spinner("Gerando e validando combinações..."):
        apostas, infos, tentativas = gerar_apostas(cfg)

    if len(apostas) < cfg["qtd_jogos"]:
        st.warning(
            f"Foram encontradas {len(apostas)} de {cfg['qtd_jogos']} apostas após {tentativas:,} tentativas. "
            "Tente afrouxar algum filtro ou verificar o aviso de conflito acima."
        )
    else:
        st.success(f"{len(apostas)} apostas geradas com sucesso em {tentativas:,} tentativas!")

    if apostas:
        # Registra geração imutável com hash chain e IP do cliente
        client_ip = get_client_ip()
        cfg_publica = {k: (sorted(list(v)) if isinstance(v, set) else v) for k, v in cfg.items() if k not in ("senas_historicas", "contagem_hist")}
        registro = registrar_geracao(client_ip, len(apostas), cfg["qtd_dezenas"], apostas, cfg_publica)

        todos_nums = [n for a in apostas for n in a]
        cobertura = len(set(todos_nums))
        valor_unit = VALORES_APOSTAS.get(cfg["qtd_dezenas"], 0.0)
        investimento_total = valor_unit * len(apostas)

        c1, c2, c3, c4 = st.columns(4)
        c1.metric("Apostas Geradas", len(apostas))
        c2.metric("Investimento Total", fmt_brl(investimento_total))
        c3.metric("Dezenas Distintas Cobertas", f"{cobertura} / 60")
        c4.metric("Tentativas Avaliadas", f"{tentativas:,}")

        st.info(
            f"🔒 **Comprovante Imutável Registrado (ID #{registro['id']})**\n\n"
            f"* **Data/Hora (UTC):** `{registro['timestamp_utc']}`\n"
            f"* **IP registrado:** `{registro['client_ip']}`\n"
            f"* **Hash SHA-256:** `{registro['record_hash']}`\n"
            f"* **Hash anterior:** `{registro['prev_hash']}`"
        )

        linhas_tabela = []
        linhas_txt = []
        for idx, info in enumerate(infos, start=1):
            fmt = " - ".join(f"{n:02d}" for n in info["dezenas"])
            linhas_txt.append(f"Jogo {idx:02d}: {fmt}")
            linhas_tabela.append({
                "Jogo": idx, "Dezenas": fmt,
                "P/I": f"{info['pares']}/{info['impares']}",
                "B/A": f"{info['baixos']}/{info['altos']}",
                "Soma": info["soma"], "Amp": info["amplitude"], "Gap": info["maior_gap"],
                "Quad": info["quadrantes"], "Mold": info["moldura"], "Primos": info["primos"],
                "Centro": f"({info['centro_linha']}, {info['centro_coluna']})",
                "DP": info["desvio_padrao"], "Dobradinhas": info["qtd_dobradinhas"],
            })

        df = pd.DataFrame(linhas_tabela)
        st.dataframe(df, use_container_width=True, hide_index=True)

        csv_data = df.to_csv(index=False).encode("utf-8")
        txt_data = "\n".join(linhas_txt).encode("utf-8")
        col_d1, col_d2 = st.columns(2)
        col_d1.download_button("⬇️ Baixar CSV (com auditoria)", csv_data, "apostas_mega.csv", "text/csv")
        col_d2.download_button("⬇️ Baixar TXT (só os jogos)", txt_data, "apostas_mega.txt", "text/plain")

        st.divider()
        st.subheader("🖼️ Volantes Preenchidos (Guia Visual para Impressão)")

        if os.path.exists("canhoto.png"):
            grupos = [apostas[i:i + 3] for i in range(0, len(apostas), 3)]
            cols_vol = st.columns(min(len(grupos), 3))
            lista_imagens_volantes = []

            for v_idx, grupo in enumerate(grupos):
                img_vol = gerar_volante_preenchido(grupo, "canhoto.png")
                lista_imagens_volantes.append(img_vol)
                buf = io.BytesIO()
                img_vol.save(buf, format="PNG")
                with cols_vol[v_idx % len(cols_vol)]:
                    st.image(img_vol, caption=f"Volante {v_idx + 1} (Jogos {v_idx * 3 + 1} a {v_idx * 3 + len(grupo)})")
                    st.download_button(f"⬇️ Baixar Volante {v_idx + 1}", buf.getvalue(), f"volante_{v_idx + 1}.png", "image/png", key=f"dl_vol_{v_idx}")

            pdf_bytes = gerar_pdf_volantes(lista_imagens_volantes, registro_auditoria=registro)
            st.download_button(
                "🖨️ Baixar PDF A4 Paisagem (Volantes + Explicação + Hash)",
                pdf_bytes, "volantes_megasena_a4.pdf", "application/pdf", key="dl_pdf_volantes"
            )
        else:
            st.info("Coloque o arquivo `canhoto.png` na mesma pasta do `app.py` para gerar os volantes.")


# ===================== ÁREA DE AUDITORIA (PROTEGIDA POR SENHA) =====================
st.divider()
with st.expander("🔐 Área de Auditoria (Admin - consultar gerações e validar hashes)"):
    if not ADMIN_PASSWORD:
        st.warning("Defina a variável de ambiente `ADMIN_PASSWORD` no EasyPanel para liberar o acesso ao histórico de auditoria.")
    else:
        senha_digitada = st.text_input("Senha de administrador", type="password", key="admin_pwd_input")
        if senha_digitada:
            if senha_digitada == ADMIN_PASSWORD:
                ok_chain, total_reg, erros_chain, registros = verificar_integridade_chain()

                if total_reg == 0:
                    st.info("Nenhuma geração registrada no banco ainda.")
                else:
                    if ok_chain:
                        st.success(f"Corrente íntegra! Todos os {total_reg} registros passaram na validação SHA-256.")
                    else:
                        st.error("Atenção: foram detectadas quebras na corrente de hashes!")
                        for err in erros_chain:
                            st.write(f"- {err}")

                    # Exibe do mais recente para o mais antigo
                    regs_desc = list(reversed(registros))
                    tabela_audit = []
                    for r in regs_desc:
                        try:
                            jogos_lista = json.loads(r["apostas_json"])
                            jogos_fmt = " | ".join("-".join(f"{n:02d}" for n in j) for j in jogos_lista)
                        except Exception:
                            jogos_fmt = r["apostas_json"]

                        tabela_audit.append({
                            "ID": r["id"],
                            "Data/Hora (UTC)": r["timestamp_utc"],
                            "IP": r["client_ip"],
                            "Qtd": f"{r['qtd_jogos']}x{r['qtd_dezenas']}",
                            "Status": "OK" if r["integro"] else "ERRO",
                            "Apostas": jogos_fmt,
                            "Hash SHA-256": r["record_hash"],
                        })

                    df_audit = pd.DataFrame(tabela_audit)
                    st.dataframe(df_audit, use_container_width=True, hide_index=True)

                    col_a1, col_a2 = st.columns(2)
                    col_a1.download_button(
                        "⬇️ Baixar Auditoria (CSV)",
                        df_audit.to_csv(index=False).encode("utf-8"),
                        "auditoria_geracoes.csv",
                        "text/csv",
                        key="dl_audit_csv",
                    )
                    if os.path.exists(DB_PATH):
                        with open(DB_PATH, "rb") as fdb:
                            col_a2.download_button(
                                "⬇️ Baixar Banco SQLite (.db)",
                                fdb.read(),
                                "auditoria_geracoes.db",
                                "application/octet-stream",
                                key="dl_audit_db",
                            )
            else:
                st.error("Senha incorreta.")