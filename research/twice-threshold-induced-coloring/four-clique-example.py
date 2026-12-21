"""Replay a ten-edge input at the upper bound of the four-clique result."""

from itertools import combinations

vertices = range(7)
threshold = 4
red = {(0, 1), (1, 2), (2, 3), (0, 4), (1, 5)}
blue = {(0, 2), (0, 3), (1, 3), (2, 6), (5, 6)}
edges = red | blue
assert len(vertices) == 2 * threshold - 1
assert not red & blue
assert len(edges) == 2 * threshold + 2

maximum = {color: 0 for color in ("red", "blue")}
examined = 0
for size in range(len(vertices) + 1):
    for subset in combinations(vertices, size):
        examined += 1
        induced = set(combinations(subset, 2)) & edges
        if induced <= red:
            maximum["red"] = max(maximum["red"], len(induced))
        if induced <= blue:
            maximum["blue"] = max(maximum["blue"], len(induced))

assert maximum == {"red": 3, "blue": 3}
print(f"{examined} vertex subsets, monochromatic maxima {maximum}")
