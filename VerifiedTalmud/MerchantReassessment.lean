import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 31a:15-17. Yosef’s delayed merchant learns of the shipwreck only later. Eleazar comments that the beneficiary may not recognize the miracle.
MODEL: Use objective escape and recognition after news arrives as separate predicates. Hold the missed voyage fixed.
-/
namespace Talmud.MerchantReassessment
open Catalog

def test (v : Person) (recognition : Prop) (wreck news now : Nat) := v=«rav-yosef-b-chiyya» ∧ wreck≤now ∧ (recognition → news≤now)

theorem criterion (w n t : Nat) :
    test «rav-yosef-b-chiyya» False w n t ∧ ¬test «rav-yosef-b-chiyya» True w n t ↔ w≤t ∧ t<n := by
  simp [test] at * <;> grind

theorem boundary (w n : Nat) :
    (∀ t, test «rav-yosef-b-chiyya» False w n t → test «rav-yosef-b-chiyya» True w n t) ↔ n≤w := by
  constructor
  · intro h
    have k := h w
    simpa [test] using k
  · intro h t
    simp [test] <;> omega

end Talmud.MerchantReassessment
