import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:1:9. Reish Lakish defends priority of the morning daily offering. The section offers two evening orders, swapping Passover and incense.
MODEL: Assume the morning service first and evening daily service before both middle acts. Use distinct integral times and terminate at the lamp service.
-/
namespace Talmud.EveningOrderAlternatives
open Catalog

def test (v : Person) (morning daily pass incense lamps : Nat) := v=«rabbi-shimon-b-lakish» ∧ morning<daily ∧ (daily<pass ∧ pass<incense ∧ incense<lamps ∨ daily<incense ∧ incense<pass ∧ pass<lamps)

theorem criterion (m d p i l : Nat) (h : test «rabbi-shimon-b-lakish» m d p i l) :
    test «rabbi-shimon-b-lakish» m d i p l ∧ m+4≤l := by
  simp [test] at * <;> grind

theorem boundary (m d p i l : Nat) (h : test «rabbi-shimon-b-lakish» m d p i l) (k : l=m+4) :
    p+i=2*m+5 ∧ d=m+1 := by
  simp [test] at * <;> grind

end Talmud.EveningOrderAlternatives
