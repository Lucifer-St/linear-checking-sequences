import GridRename
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open AffineEnergy

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``white_expand, ``black_expand, ``decompose, ``energy_eq,
    ``squares_zero_iff, ``energy_zero_iff, ``transfer, ``affine_unique,
    ``nextA_of_ports, ``nextB_of_ports, ``nextC_of_ports,
    ``Alignment.matchA, ``Alignment.matchB, ``Alignment.matchC,
    ``views_of_alignments, ``transfer_aligned,
    ``Named.System.pairings, ``Named.pull_system, ``Named.pull_views, ``Named.pull_zero,
    ``Named.recover_rows, ``Named.named_rigidity,
    ``AffineGrid.Permut.maps, ``AffineGrid.Reach.refl,
    ``AffineGrid.Reach.next, ``AffineGrid.Reach.trans,
    ``AffineGrid.closed_back, ``AffineGrid.Reach.reverse,
    ``AffineGrid.Reach.inverse, ``AffineGrid.exchange_twice,
    ``AffineGrid.splice_joins, ``AffineGrid.splice_preserves,
    ``AffineGrid.splice_pass, ``AffineGrid.separated,
    ``AffineGrid.row_system, ``AffineGrid.zero_rows,
    ``AffineGrid.row_separated, ``AffineGrid.resolve_projections,
    ``AffineGrid.step_alpha, ``AffineGrid.step_beta,
    ``AffineGrid.step_product, ``AffineGrid.product_power,
    ``AffineGrid.all_windows, ``AffineGrid.rotate_map,
    ``AffineGrid.relabel, ``AffineGrid.SameReading.conjugate,
    ``AffineGrid.Conjugate.wordIso, ``AffineGrid.cycles_exist,
    ``AffineGrid.Conjugate.reading, ``AffineGrid.reading_iff,
    ``AffineGrid.grid_size, ``AffineGrid.Nearby.trans,
    ``AffineGrid.stitch, ``AffineGrid.double_half,
    ``AffineGrid.half_double, ``AffineGrid.double_carry,
    ``AffineGrid.shift_repr, ``AffineGrid.unshift,
    ``AffineGrid.reshift, ``AffineGrid.shift_carry,
    ``AffineGrid.divisible, ``AffineGrid.base_ranges,
    ``AffineGrid.diamond, ``AffineGrid.packing,
    ``AffineGrid.palette_covers, ``AffineGrid.decoded_windows,
    ``AffineGrid.grid_energy, ``AffineGrid.grid_rigid,
    ``AffineGrid.grid_theorem, ``AffineGrid.single_tour,
    ``AffineGrid.align_cycles, ``AffineGrid.Renaming.push_perm,
    ``AffineGrid.Renaming.move_tours, ``AffineGrid.Renaming.move_reading,
    ``AffineGrid.Renaming.move_windows, ``AffineGrid.prescribed_grid,
    ``AffineGrid.ceiling_iff]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless permitted.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {declarations.length} declarations"
