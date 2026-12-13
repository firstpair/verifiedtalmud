import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:5:3. Zeira offers six sowings and six gatherings, Jonah proposes seven gatherings, and Egyptian beans furnish a five-gathering objection.
MODEL: Compare exact proposed counts over six sowings and relate discrepancies to combined or extra gatherings.
-/
namespace Talmud.HarvestObjection
open Catalog

def expected (v : Person) := if v=«rabbi-yonah» then 7 else 6

def fits (v : Person) (combined extra : Nat) :=
  6 + extra = expected v + combined

theorem disparity (c e : Nat) :
    (fits «rav-zera» c e ↔ e=c) ∧ (fits «rabbi-yonah» c e ↔ e=c+1) := by
  simp [fits, expected, «rav-zera», «rabbi-yonah»]; omega

theorem objection (c e : Nat) (h : e<c) :
    ¬fits «rav-zera» c e ∧ ¬fits «rabbi-yonah» c e := by
  have ⟨a,b⟩ := disparity c e
  rw [a,b]; omega

theorem residual (c e : Nat) (h : 6+e=5+c) :
    expected «rabbi-yonah» + c = 6+e+2 ∧ expected «rav-zera» + c = 6+e+1 := by
  simp [expected, «rav-zera», «rabbi-yonah»]; omega

end Talmud.HarvestObjection
