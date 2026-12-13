import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 10a:4. Meir's extra day compared with the thirty days reported for Elazar in :5.
MODEL: Days since completion of twenty-four months within the year at issue. Compare lower age cutoffs only.
-/
namespace Talmud.BullockInterval
open Catalog

def counts (v : Person) (d : Nat) :=
  if v=«rabbi-meir» then 1≤d else 30≤d

theorem between (d : Nat) :
    (counts «rabbi-meir» d ∧ ¬30≤d) ↔ 1≤d ∧ d≤29 := by
  simp [counts]; omega

theorem canDistinguish (a b : Nat) (h : a≤b) :
    (∃ d, a≤d ∧ d≤b ∧ counts «rabbi-meir» d ∧ ¬30≤d) ↔
    a≤29 ∧ 1≤b := by
  change (∃ d, a≤d ∧ d≤b ∧ 1≤d ∧ ¬30≤d) ↔ _
  constructor
  · rintro ⟨d,x,y,z,w⟩; omega
  · intro _; exact ⟨max a 1,by omega,by omega,by omega,by omega⟩

end Talmud.BullockInterval
