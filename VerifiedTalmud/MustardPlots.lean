import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:7:1–2. Keep the mustard interpolation separate from
the arrangement of mixed plots. Test the rectangular reading of note 155.
MODEL: natural coordinates start at one. Jailed means that every diagonal
neighbor of a selected rectangle is selected. The checks use no native code.
-/

namespace Talmud.MustardPlots
open Catalog

abbrev Cell := Nat × Nat

def clean (xs : List Cell) (p : Cell) : Bool :=
  let r := p.1
  let c := p.2
  !(xs.contains (r+1,c) || xs.contains (r,c+1)) &&
    !(xs.contains (r-1,c-1) && xs.contains (r-1,c+1) &&
      xs.contains (r+1,c-1) && xs.contains (r+1,c+1))

def grid (xs : List Cell) : Prop :=
  xs.Nodup ∧ xs.all (fun p =>
    1 ≤ p.1 && p.1 ≤ 4 && 1 ≤ p.2 && p.2 ≤ 6) = true

def layout (teacher : Person) (xs : List Cell) :=
  grid xs ∧ teacher = «rabbi-meir»

def ten : List Cell :=
  [(1,1),(1,3),(1,5),(2,2),(2,4),(2,6),(3,1),(3,5),(4,2),(4,4)]

theorem localDoesNotForceNine :
    ∃ xs, layout «rabbi-meir» xs ∧ xs.all (clean xs) = true ∧ xs.length > 9 := by
  refine ⟨ten, ⟨?_, rfl⟩, ?_, ?_⟩
  · unfold grid
    decide
  · decide
  · decide

theorem countInsufficient :
    ∃ xs ys, layout «rabbi-meir» xs ∧ layout «rabbi-meir» ys ∧
      xs.length = ys.length ∧ xs.all (clean xs) = true ∧ ys.all (clean ys) = false := by
  refine ⟨[(1,1),(2,2)], [(1,1),(1,2)], ⟨?_, rfl⟩, ⟨?_, rfl⟩,
    rfl, ?_, ?_⟩
  all_goals try unfold grid
  all_goals decide

def surrounded : List Cell := [(2,2),(1,1),(1,3),(3,1),(3,3)]

theorem jailIndependent :
    layout «rabbi-meir» surrounded ∧
    surrounded.all (fun p => !surrounded.contains (p.1+1,p.2) &&
      !surrounded.contains (p.1,p.2+1)) = true ∧
    surrounded.all (clean surrounded) = false := by
  refine ⟨⟨?_, rfl⟩, ?_, ?_⟩
  · unfold grid
    decide
  · decide
  · decide

def mustard (sage : Person) (patches : Nat) :=
  sage = «rabbi-meir» ∧ patches ≤ 2

theorem separateFields (x y : Nat) (a : mustard «rabbi-meir» x)
    (b : mustard «rabbi-meir» y) :
    ¬mustard «rabbi-meir» (x+y) ↔
    (x = 2 ∧ 0 < y) ∨ (0 < x ∧ y = 2) := by
  simp [mustard] at *
  omega

end Talmud.MustardPlots
