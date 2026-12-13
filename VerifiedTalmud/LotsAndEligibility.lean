import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 62b:16-19. Rav Ḥisda explains liability for both goats before lots through same-day fitness for the outer rite. Only one counts after assignment.
MODEL: Count independent pairs before and after lots and hold other eligibility conditions fixed.
-/
namespace Talmud.LotsAndEligibility
open Catalog

def test (v : Person) (before after pairs counted : Nat) := v=«rav-chisda» ∧ before+after=pairs ∧ counted=2*before+after

theorem criterion (b a p c : Nat) (h : test «rav-chisda» b a p c) :
    c-p=b ∧ 2*p-c=a := by
  simp [test] at * <;> grind

theorem boundary (b a p c k : Nat) (h : test «rav-chisda» b a p c) :
    test «rav-chisda» (b-k) (a+k) p (c-k) ↔ k≤b := by
  simp [test] at * <;> grind

end Talmud.LotsAndEligibility
