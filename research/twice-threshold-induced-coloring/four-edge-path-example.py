from itertools import combinations

vertices = range(9)
edges = {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,8),(4,8)}
red = {(0,1),(2,3),(4,5),(5,6),(6,7)}
blue = edges-red
tested = 0
for size in range(len(vertices)+1):
    for selected in combinations(vertices, size):
        inside = {edge for edge in edges if all(x in selected for x in edge)}
        if len(inside) >= 5:
            tested += 1
            assert inside & red and inside & blue
print(f"vertices={len(vertices)} edges={len(edges)} red={len(red)} blue={len(blue)}")
print(f"induced vertex sets tested={2**len(vertices)} sets with at least five edges={tested}; each has both colors")
