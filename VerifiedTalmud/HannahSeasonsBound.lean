import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 38b:3. Mar Zutra interprets Hannah’s seasons and days as minimum plurals.
MODEL: Use the translation’s three months per season, fixed positive month length exceeding two days and two seasons plus two days as the textual minimum. No clinical claim.
-/
namespace Talmud.HannahSeasonsBound
open Catalog

def test (v w : Person) (m t : Nat) := v=«mar-zutra» ∧ w=«hannah» ∧ (2<m ∧ t=6*m+2)

theorem criterion (m t : Nat) (h : test «mar-zutra» «hannah» m t) :
    6*m<t ∧ t<7*m := by
  simp [test,«mar-zutra»,«hannah»] at * <;> grind

theorem boundary (m t k : Nat) (h : test «mar-zutra» «hannah» m t) :
    t+k<7*m ↔ k<m-2 := by
  simp [test,«mar-zutra»,«hannah»] at * <;> grind

end Talmud.HannahSeasonsBound
