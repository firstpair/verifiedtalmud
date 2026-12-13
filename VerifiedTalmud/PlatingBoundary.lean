import VerifiedTalmud.Catalog
/-! Rosh Hashanah 27a:1. SOURCE: Abaye distinguishes the plated region
from the place of contact. MODEL: number positions from the rim. Contact
and plating occupy nonempty half-open intervals in a discrete model. -/
namespace Talmud.PlatingBoundary
open Catalog

def clearOf (p : Person) (contact start width : Nat) :=
  p = «abaye» ∧ ¬∃ i, i < contact ∧ start ≤ i ∧ i < start + width

theorem criterion (c s w : Nat) : clearOf «abaye» c s w ↔ w = 0 ∨ c ≤ s := by
  unfold clearOf
  constructor
  · rintro ⟨_,h⟩
    by_cases a : w = 0
    · exact .inl a
    · by_cases b : c ≤ s
      · exact .inr b
      · exact False.elim (h ⟨s,by omega,by omega,by omega⟩)
  · intro h
    refine ⟨rfl,?_⟩
    rintro ⟨i,a,b,d⟩
    omega

theorem startsAt (c w : Nat) : clearOf «abaye» c c w := (criterion _ _ _).mpr (.inr (by omega))

theorem intrusion (c w : Nat) : ¬clearOf «abaye» (c+1) c (w+1) := by
  rw [criterion]
  omega

theorem wider (c s w v : Nat) (hw : w > 0) (hv : v > 0) :
    clearOf «abaye» c s w ↔ clearOf «abaye» c s v := by
  rw [criterion,criterion]
  omega

end Talmud.PlatingBoundary
