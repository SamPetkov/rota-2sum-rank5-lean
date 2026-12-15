"""Rotate five rows of spanning trees and check each column on the cycle.

Install Pillow and run python make_motion.py to write motion.gif beside this file.
"""
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageColor, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY = "#0B192B"
INK = "#F7F1DE"
MUTED = "#A4BBD0"
TEAL = "#57DECC"
GOLD = "#FFC567"
CORAL = "#FF837A"
LINE = "#30485F"
PANEL = "#152C42"


@lru_cache(None)
def font(size, bold):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(d, x, y, value, size=21, color=INK, bold=False, anchor="mm"):
    d.text((round(S * x), round(S * y)), str(value),
           font=font(size, bold), fill=color, anchor=anchor)


def scale(*coords):
    return tuple(round(S * n) for n in coords)


def ease(u):
    u = min(1, max(0, u))
    return u * u * (3 - 2 * u)


def mix(a, b, t):
    return tuple(round(x + t * (y - x)) for x, y in
                 zip(ImageColor.getrgb(a), ImageColor.getrgb(b)))


STEPS, INTERVAL = 156, 80
EDGES = "ABCDEF"
ROWS = tuple(EDGES.replace(missing, "") for missing in "AEDCB")
FINAL = tuple(row[-i:] + row[:-i] for i, row in enumerate(ROWS))
COLS = tuple("".join(col) for col in zip(*FINAL))
VERTICES = [(618, 137), (750, 137), (750, 269),
            (618, 269), (486, 269), (486, 137)]
LETTERS = [(684, 109), (779, 203), (684, 296),
           (552, 296), (457, 203), (552, 109)]
PITCH = 54
ORIGIN = (76, 69)


def check():
    for a, b in zip(ROWS, FINAL):
        assert sorted(a) == sorted(b)
    for tree in ROWS + COLS:
        assert len(tree) == len(set(tree)) == 5
        reached = {0}
        for _ in range(5):
            for i, edge in enumerate(EDGES):
                ends = {i, (i + 1) % 6}
                if edge in tree and ends & reached:
                    reached |= ends
        assert reached == set(range(6))  # Connected with six vertices, five edges.
        assert sorted([sum(e in side for e in tree)
                       for side in ("ABC", "DEF")]) == [2, 3]


def color(edge):
    return TEAL if edge in "ABC" else GOLD


def draw_array(im, d, t, row, col):
    x, y = ORIGIN
    n = 5 * PITCH
    layer = Image.new("RGB", scale(n, n), NAVY)
    brush = ImageDraw.Draw(layer)
    for i, letters in enumerate(ROWS):
        move = ease((t - 54 - i * 3) / 21) * (1 - ease((t - 137) / 17))
        offset = i * move
        for j, edge in enumerate(letters):
            center = (j + offset + .5) % 5
            bright = i == row or (col is not None and (i + j) % 5 == col)
            tone = color(edge)
            paint = tone if bright else mix(PANEL, tone, .10)
            # Duplicate boundary tiles onto the other side of a clipped strip.
            for wrap in (-5, 0, 5):
                cx, cy = PITCH * (center + wrap), PITCH * (i + .5)
                if -25 < cx < n + 25:
                    brush.rounded_rectangle(scale(cx - 23, cy - 23, cx + 23, cy + 23),
                                            radius=8 * S, fill=paint)
                    label(brush, cx, cy - 1, edge, 26, NAVY if bright else tone, True)
    im.paste(layer, scale(x, y))
    for k in range(5):
        cx = x + PITCH * (k + .5)
        cy = y + PITCH * (k + .5)
        label(d, x - 21, cy, k + 1, 17, INK if row == k else MUTED, True)
        label(d, cx, y - 11, k + 1, 17, INK if col == k else MUTED, True)
    if row is not None:
        cy = y + PITCH * row
        box = scale(x - 3, cy - 2, x + n + 3, cy + PITCH + 2)
    elif col is not None:
        cx = x + PITCH * col
        box = scale(cx - 2, y - 3, cx + PITCH + 2, y + n + 3)
    else:
        return
    d.rounded_rectangle(box, radius=11 * S, outline=INK, width=2 * S)


def draw_graph(d, t, tree):
    seam = 1 - ease((t - 5) / 11) + ease((t - 144) / 11)
    if seam > 0:
        d.line(scale(618, 137, 618, 137 + 132 * seam), fill=CORAL, width=5 * S)
    for i, edge in enumerate(EDGES):
        a, b = VERTICES[i], VERTICES[(i + 1) % 6]
        if edge in tree:
            d.line(scale(*a, *b), fill=color(edge), width=7 * S)
        else:
            for j in range(10):
                coords = [x + (y - x) * w / 10
                          for w in (j, j + .5) for x, y in zip(a, b)]
                d.line(scale(*coords), fill=LINE, width=3 * S)
        label(d, *LETTERS[i], edge, 23, color(edge) if edge in tree else MUTED, True)
    for x, y in VERTICES:
        d.ellipse(scale(x - 9, y - 9, x + 9, y + 9),
                  fill=INK, outline=NAVY, width=2 * S)


def frame(t):
    im = Image.new("RGB", scale(*SIZE), NAVY)
    d = ImageDraw.Draw(im)
    row = (t - 18) // 7 if 18 <= t < 53 else None
    col = (t - 89) // 9 if 89 <= t < 134 else None
    tree = EDGES
    if row is not None:
        tree = ROWS[row]
        left, right = "Read across", f"Row {row + 1} omits {next(e for e in EDGES if e not in tree)}"
    elif col is not None:
        tree = COLS[col]
        left, right = "Read down", f"Column {col + 1} omits {next(e for e in EDGES if e not in tree)}"
    elif t < 18:
        left, right = "Five input trees", "Erase the shared edge"
    elif t < 89:
        left, right = "Rotate each row", "The six available edges"
    else:
        left, right = "Restore the rows", "Rejoin the squares"
    label(d, 210, 26, left, 24, INK, True)
    label(d, 618, 26, right, 24, INK, True)
    d.line(scale(405, 28, 405, 390), fill=LINE, width=S)
    draw_array(im, d, t, row, col)
    draw_graph(d, t, tree)
    if tree != EDGES:
        bottom = "Five distinct edges"
        outcome = "All six vertices connected"
    else:
        bottom = "One tree per row"
        outcome = "Two squares" if t < 15 or t > 145 else "One cycle of six edges"
    label(d, 210, 379, bottom, 21, MUTED, True)
    label(d, 618, 379, outcome, 21, TEAL if tree != EDGES else MUTED, True)
    return im


def render():
    frames = [frame(t).resize(SIZE, Image.Resampling.LANCZOS) for t in range(STEPS)]
    # A shared palette keeps stationary parts still between frames.
    sample = Image.new("RGB", (SIZE[0], SIZE[1] * 5), NAVY)
    for i in range(5):
        sample.paste(frames[i * (STEPS - 1) // 4], (0, i * SIZE[1]))
    palette = sample.quantize(240)
    images = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    images[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=images[1:], loop=0, duration=INTERVAL, optimize=True)


if __name__ == "__main__":
    check()
    render()
