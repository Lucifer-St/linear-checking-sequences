import NamedRigidity

/- A reading is a list of directed cycles, each starting at any one
   of its positions. Compare two readings by choosing the order and
   starting positions independently on each side. -/
namespace AffineGrid
open AffineEnergy AffineEnergy.Named

variable {X Y C : Type}

def rotate : List X → List X
  | [] => []
  | x :: xs => xs ++ [x]

theorem rotate_map (tag : X → Y) (xs : List X) :
    (rotate xs).map tag = rotate (xs.map tag) := by
  cases xs <;> simp [rotate]

structure Cycles (names : List X) (f : X → X) (tours : List (List X)) : Prop where
  covers : tours.flatten.Perm names
  follows : ∀ xs ∈ tours, xs ≠ [] ∧ xs.map f = rotate xs

def SameReading (names : List X) (color : X → C) (ref alt : X → X) : Prop :=
  ∃ src dst : List (List X), Cycles names alt src ∧ Cycles names ref dst ∧
    src.map (List.map color) = dst.map (List.map color)

def Conjugate (names : List X) (color : X → C) (ref alt : X → X) : Prop :=
  ∃ tag : X → X, (names.map tag).Perm names ∧
    (∀ x ∈ names, color (tag x) = color x) ∧ (∀ x ∈ names, tag (alt x) = ref (tag x))

theorem relabel (fallback : X → Y) {xs : List X} {ys : List Y} (nd : xs.Nodup) (same : xs.length = ys.length) :
    ∃ tag : X → Y, xs.map tag = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fallback, rfl⟩
    | cons => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      rw [List.nodup_cons] at nd
      obtain ⟨tag, eq⟩ := ih (ys := ys) nd.2 (by simpa using same)
      let g := fun t => if t = x then y else tag t
      have h : xs.map g = xs.map tag := by
        apply List.map_congr_left
        intro t ht
        have ne : t ≠ x := fun e => nd.1 (e ▸ ht)
        simp [g, ne]
      refine ⟨g, ?_⟩
      rw [List.map_cons, h, eq]
      simp [g]

private theorem match_tours {src dst : List (List X)} {color : X → C} {tag : X → X}
    (same : src.map (List.map color) = dst.map (List.map color))
    (eq : src.flatten.map tag = dst.flatten) :
    src.map (List.map tag) = dst := by
  induction src generalizing dst with
  | nil =>
    cases dst <;> simp_all only [List.map_nil, List.map_cons, reduceCtorEq]
  | cons xs src ih =>
    cases dst with
    | nil => simp at same
    | cons ys dst =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at same
      rw [List.flatten_cons, List.map_append, List.flatten_cons] at eq
      have len := congrArg List.length same.1
      rw [List.length_map, List.length_map] at len
      have parts := List.append_inj eq (by rw [List.length_map, len])
      rw [List.map_cons, parts.1, ih same.2 parts.2]

/-- Equal lists of colored words supply a position bijection. Even
    repeated words and repeated colors are matched with multiplicity. -/
theorem SameReading.conjugate {names : List X} {color : X → C} {ref alt : X → X}
    (obs : SameReading names color ref alt) (nd : names.Nodup) :
    Conjugate names color ref alt := by
  obtain ⟨src, dst, s, d, same⟩ := obs
  obtain ⟨tag, eq⟩ := relabel id (s.covers.nodup_iff.mpr nd)
    (s.covers.length_eq.trans d.covers.length_eq.symm)
  have paired := match_tours same eq
  refine ⟨tag, ?_, ?_, ?_⟩
  · have p := s.covers.symm.map tag
    rw [eq] at p
    exact p.trans d.covers
  · have h : src.flatten.map (color ∘ tag) = src.flatten.map color := by
      rw [← List.map_map, eq, List.map_flatten, List.map_flatten, same]
    intro x hx
    exact List.map_inj_left.mp h x (s.covers.mem_iff.mpr hx)
  · intro x hx
    obtain ⟨xs, hs, pos⟩ := List.mem_flatten.mp (s.covers.mem_iff.mpr hx)
    have hd : xs.map tag ∈ dst := paired ▸ List.mem_map_of_mem hs
    have h : xs.map (tag ∘ alt) = xs.map (ref ∘ tag) := by
      rw [← List.map_map, (s.follows xs hs).2, rotate_map, ← (d.follows _ hd).2, List.map_map]
    exact List.map_inj_left.mp h x pos

/-- A common directed reading yields precisely the witnesses used in
    the named rigidity proof after applying any color decoder. -/
theorem Conjugate.wordIso {names : List X} {color : X → C} {ref alt : X → X}
    {p : X → Black} {decode : C → Color}
    (obs : Conjugate names color ref alt) (h : ∀ x, decode (color x) = (p x).color) :
    ∃ tag, WordIso names p ref alt tag := by
  obtain ⟨tag, perm, col, step⟩ := obs
  refine ⟨tag, perm, ?_, step⟩
  intro x hx
  rw [← h, ← h x, col x hx]

/- Extract a first cycle by successively removing its next vertex
   from the unused names. The pending output z and the remaining
   outputs must cover the start x and the unused names. -/
private theorem close_cycle {f : X → X} {x z : X} {rest : List X}
    (perm : (z :: rest.map f).Perm (x :: rest)) (n : Nat) (h : rest.length ≤ n) :
    ∃ ys unused : List X, rest.Perm (ys ++ unused) ∧
      z :: ys.map f = ys ++ [x] ∧ (unused.map f).Perm unused := by
  classical
  induction n generalizing z rest with
  | zero =>
    have hr : rest = [] := by simpa using h
    subst rest
    have hz : z = x := by simpa using perm
    subst z
    exact ⟨[], [], .refl _, rfl, .refl _⟩
  | succ n ih =>
    by_cases hz : z = x
    · subst z
      exact ⟨[], rest, .refl _, rfl, perm.cons_inv⟩
    have mem := perm.mem_iff.mp (List.mem_cons_self (a := z))
    have hz' : z ∈ rest := (List.mem_cons.mp mem).resolve_left hz
    have shift := List.perm_cons_erase hz'
    have shorter := shift.length_eq
    rw [List.length_cons] at shorter
    have next := ((List.Perm.cons z (shift.map f).symm).trans perm).trans
      ((List.Perm.cons x shift).trans (.swap z x _))
    rw [List.map_cons] at next
    obtain ⟨ys, unused, visits, follows, leftover⟩ := ih next.cons_inv (by omega)
    exact ⟨z :: ys, unused, shift.trans (.cons z visits), by
      rw [List.map_cons, follows, List.cons_append], leftover⟩

private theorem split_cycles {names : List X} {f : X → X}
    (perm : (names.map f).Perm names) (n : Nat) (h : names.length ≤ n) :
    ∃ tours, Cycles names f tours := by
  induction n generalizing names with
  | zero =>
    have hn : names = [] := by simpa using h
    subst names
    exact ⟨[], .refl _, by simp⟩
  | succ n ih =>
    cases names with
    | nil => exact ⟨[], .refl _, by simp⟩
    | cons x xs =>
      rw [List.map_cons] at perm
      obtain ⟨ys, unused, visits, follows, leftover⟩ := close_cycle perm _ (Nat.le_refl _)
      have len := visits.length_eq
      rw [List.length_append] at len
      rw [List.length_cons] at h
      obtain ⟨tours, covered, next⟩ := ih leftover (by omega)
      refine ⟨(x :: ys) :: tours, ?_, ?_⟩
      · rw [List.flatten_cons, List.cons_append]
        exact .cons x ((List.Perm.append_left ys covered).trans visits.symm)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | hm
        · exact ⟨by simp, follows⟩
        · exact next _ hm

/-- Every finite permutation has a reading by actual directed cycles. -/
theorem cycles_exist {names : List X} {f : X → X} (perm : (names.map f).Perm names) :
    ∃ tours, Cycles names f tours :=
  split_cycles perm _ (Nat.le_refl _)

theorem Conjugate.reading {names : List X} {color : X → C} {ref alt : X → X}
    (obs : Conjugate names color ref alt) (perm : (names.map alt).Perm names) :
    SameReading names color ref alt := by
  obtain ⟨tag, visit, col, succ⟩ := obs
  obtain ⟨tours, src⟩ := cycles_exist perm
  have mem (xs) (hx : xs ∈ tours) (x) (h : x ∈ xs) : x ∈ names :=
    src.covers.mem_iff.mp (List.mem_flatten.mpr ⟨xs, hx, h⟩)
  refine ⟨tours, tours.map (List.map tag), src, ⟨?_, ?_⟩, ?_⟩
  · rw [← List.map_flatten]
    exact (src.covers.map tag).trans visit
  · intro ys hy
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hy
    have next := src.follows xs hx
    refine ⟨fun h => next.1 (List.map_eq_nil_iff.mp h), ?_⟩
    rw [← rotate_map, ← next.2, List.map_map, List.map_map]
    exact List.map_congr_left (fun t ht => (succ t (mem xs hx t ht)).symm)
  · rw [List.map_map]
    apply List.map_congr_left
    intro xs hx
    simp only [Function.comp_apply, List.map_map]
    exact List.map_congr_left (fun x h => (col x (mem xs hx x h)).symm)

/-- The list and conjugacy descriptions of the data agree, including
    when the two covers split into many cycles of repeated words. -/
theorem reading_iff {names : List X} {color : X → C} {ref alt : X → X}
    (nd : names.Nodup) (perm : (names.map alt).Perm names) :
    SameReading names color ref alt ↔ Conjugate names color ref alt :=
  ⟨fun h => h.conjugate nd, fun h => h.reading perm⟩

end AffineGrid
