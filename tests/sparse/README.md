# Finite replay of the sparse construction

Run `python -B run.py` in this directory with Python 3.10 or newer. The emitter and decoder use only the standard library. The separate no_marker.py script checks what happens if the 110 at each block start is removed. The run is sequential. It writes JSON to standard output. Compare the parsed output with [results.json](results.json). Each SHA-256 digest covers the ASCII letters of the binary word or response with no line terminator.

## Instances

The emitter marks exactly the union of the two families' terminal names, reusing the same cycle representatives in every layer. Write M for the size of this union. These are finite choices with k = dn + 3dM + u, where u denotes the remainder called eta in Section 5. Both instances have repeated colors and both ordinary and marked blocks. The tests choose m and d directly, omitting the large-k optimization of m and the condition d at most log base two of k. They retain the construction's actual code lengths, spacer bounds, cycle overlap and window size.

| m | n | d | M | u | k | W | word length | connectors | remaining routes | cells of span > 1 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 81 | 40 | 15 | 119 | 5,159 | 1,960 | 5,438,796 | 640 | 1,279 | 2,082 |
| 11 | 121 | 73 | 17 | 0 | 12,556 | 3,577 | 18,922,436 | 1,314 | 2,409 | 3,966 |

The linear order starts at the first block start, so the wrap on input zero counts as a long cell. The measured count attains the bound 2n + 1 + k − dn in both examples. The cost ledger separates the prefix, hub steps, local steps, advances to connectors and both kinds of routing. The window cost categories include the jump letter itself.

## What is recovered

1. [run.py](run.py) constructs the spliced grid and emits one preset input per row. It simulates each letter on three total tables with identical output columns. Free local targets are all self, all next or alternating in grid order. The last offset always stays fixed. The three responses in each row differ.
2. [decode.py](decode.py) receives only the state bound and the two byte strings. It recovers the zero cycle from the prefix, detects the markers and infers the parameters and block lengths. The public conventions include the lexicographically ordered palette, the two spacer bits (00 ordinary, 01 marked, 10 marked with the remainder), and layer order (hubs first, then increasing remaining offsets, basic before extended). A run ends at a jump followed by at least W zeros. The decoder receives no list of runs or representatives.
3. For each layer it collects endpoint colors without assuming where a connector landed. It checks r-symbol overlap and distinct windows, solves the three cyclic recurrences exactly, checks zero energy, reconstructs named destinations and verifies both directed readings. The first endpoint names the source of the next step. Hub inverses and the boundary marker then recover local targets. The decoder uses integer coordinates for these grid instances.
4. The three bits 110 at each block start give a unique kind of marker 0110 beginning one bit earlier. Its positions are checked on the whole ring. For an ordinary block the intervening response starts with this marker at the last offset and also at the penultimate offset with a next-state choice. Those tests see only the final bit of the incoming code before the boundary. Each all-next case checks both edge conditions at every ordinary block (66 and 104 respectively).
5. Only after the main cells are recovered does the decoder replay from the root. Each connector and every remaining route is named by its W-symbol response, including the last target. The emitter compares both outputs and both destinations at every state after aligning the recovered root. The prescribed final position is seven states past the root. The decoder has no final-state test.

## Negative controls and scope

For each alternating table, change only the final residual jump's target by one state. A second letter-by-letter simulation agrees through that jump and differs within the final W zeros. The two rooted machines are nonisomorphic because their common zero cycle fixes the names. This demonstrates ambiguity after removing the entire suffix. It does not establish minimality of W.

For each instance three deliberately corrupted records must also fail at specific checks. They damage a late boundary marker, replace an overlap code by a valid code of another color, or present an impossible final routing window. These rejection tests cover this decoder's checks for the emitted family. The six successful table comparisons and the negative controls are finite tests. They do not exhaust the free choices, search arbitrary competitors, or prove an asymptotic estimate.
