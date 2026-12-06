# Dynamic Graph Orientation in $O(\log\log n)$ Amortized Time — Lean 4 Formalization

A complete, `sorry`-free Lean 4 + Mathlib formalization of the offline orientation bound (Proposition 3 and all supporting results in Sections 1, 3, and 4) from *Dynamic Graph Orientation in $O(\log\log n)$ Amortized Time*.

## Main result

For any dynamic simple-graph update stream $G_0, \ldots, G_T$ on a finite set $V$ of $n$ vertices starting empty ($G_0 = \varnothing$) with arboricity at most an integer $1 \le \alpha \le n$, let $H = 1 + \log_2(n/\alpha)$.

- **Proposition 3 (`DynamicOrientation.offline_orientation` in `DynamicOrientation/Main.lean`):**
  There exists a universal constant $C > 0$ such that every such stream admits an offline sequence $O_0, \ldots, O_T$ of $4\alpha$-orientations with at most $C \cdot T (1 + \log_2 H)$ flips.
- **Explicit constants (`DynamicOrientation.offline_orientation_explicit` in `DynamicOrientation/Main.lean`):**
  Every such stream admits an offline sequence $O_0, \ldots, O_T$ of $4\alpha$-orientations with at most $T\bigl(118 + 23\lceil\log_{4/3} H\rceil\bigr)$ flips.

## File structure

| File | Paper section & contents |
| :--- | :--- |
| `DynamicOrientation/Stream.lean` | Section 1: dynamic update streams, arboricity, and Eq. (1) (`arboricity_edge_bound`) |
| `DynamicOrientation/Orientation.lean` | Sections 1--2: simple-graph and multigraph orientations, offline sequences, and flips |
| `DynamicOrientation/Intervals.lean` | Section 3: padded sequence $T'$, dyadic intervals, interval multigraphs $\mathcal{G}_I$, and (L1)--(L2) (`interval_multigraph_properties`) |
| `DynamicOrientation/Peeling.lean` | Sections 3--4: iterative $3\alpha$-peeling, peeling hierarchy ($V_I, C_I, P_I, E_I, M_I$), peeling orientation, tree sets ($X_I, N_I, Y_I$), and valid orientations (P1)--(P2) |
| `DynamicOrientation/SingleInterval.lean` | Section 3: Lemma 4 (`single_interval_properties`) and Observation 5 (`reserved_at_most_once_per_path`) |
| `DynamicOrientation/TreeCounting.lean` | Section 3: binary-tree counting identity (`nested_tree_counting`) and Lemma 6 (`overlaps_and_terminal_edges`) |
| `DynamicOrientation/CoreSize.lean` | Section 3: Lemma 7 (`total_core_size_explicit`, `total_core_size`) |
| `DynamicOrientation/Sweep.lean` | Section 4.1: recursive sweep $\mathrm{Visit}(I)$ and Lemma 8 (`sweep_correctness`) |
| `DynamicOrientation/Repair.lean` | Section 4.2: initial orientation (rules (a)--(b)), shortest-path repair, and Lemma 9 (`batched_repair_paths`) |
| `DynamicOrientation/EntryBounds.lean` | Section 4.3: repair sweep instantiation and Lemma 10 (`forced_crossings_and_excess_explicit`, `forced_crossings_and_excess`) |
| `DynamicOrientation/Main.lean` | Section 4.4: Proposition 3 (`offline_orientation_explicit`, `offline_orientation`) |

## Building and verifying

```bash
lake exe cache get
lake build
```

`lean-toolchain` pins Lean 4.33.1 and `lakefile.toml` pins the corresponding Mathlib release. All theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); you can verify this by appending `#print axioms DynamicOrientation.offline_orientation` and `#print axioms DynamicOrientation.offline_orientation_explicit` to `DynamicOrientation/Main.lean`.
