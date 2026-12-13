import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 8:8:9. Jonah offers an advance to someone fallen on hard times and calls it a gift after acceptance.
MODEL: Model the perceived balance as the full amount before the clarification and zero afterward. Do not infer a legal loan.
-/
namespace Talmud.DignifiedGiftTransition
open Catalog

def test (v : Person) (amount taken clarified : Nat) := v=«rabbi-yonah» ∧ taken≤amount ∧ clarified≤taken

theorem criterion (a t c : Nat) (_h : test «rabbi-yonah» a t c) :
    a-c=(a-t)+(t-c) := by
  simp [test] at * <;> grind

theorem boundary (a t c : Nat) (_h : test «rabbi-yonah» a t c) :
    a=c ↔ a=t ∧ t=c := by
  simp [test] at * <;> grind

end Talmud.DignifiedGiftTransition
