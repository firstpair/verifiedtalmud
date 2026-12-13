import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 78a:7-9. The mixed animal challenges the proposed application to donkey redemption because Rabbi Elazar permits it as a seh.
MODEL: Hold other disqualifications absent. Compare the mixed case with an ordinary qualifying animal, not Rava’s eventual scope.
-/
namespace Talmud.DonkeyRedemptionCase
open Catalog

def test (v : Person) (regular mixed : Nat) := v=«rabbi-elazar-b-shamua» ∧ 0<regular+mixed

theorem stock (r m : Nat) :
    (test «rabbi-elazar-b-shamua» r m ∧ ¬test «rabbi-elazar-b-shamua» r 0) ↔ r=0 ∧ m>0 := by
  simp [test] at * <;> omega

theorem exchange (r m k : Nat) (h : k≤r) :
    test «rabbi-elazar-b-shamua» (r-k) (m+k) ↔ test «rabbi-elazar-b-shamua» r m := by
  simp [test] at * <;> omega

end Talmud.DonkeyRedemptionCase
