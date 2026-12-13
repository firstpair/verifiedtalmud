import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 48a:7-8. Rav Nahman bar Yitzhak interprets the dispute through an unsigned deed and the sages’ valuation of its paper.
MODEL: Compare two possible grounds, valid delivery as a deed under a witness rule or paper independently worth a peruta. For the unsigned instrument the signature reading supplies no deed ground. Assume effective delivery.
-/
namespace Talmud.UnsignedBetrothalValue
open Catalog

def test (v : Person) (t : Prop) (x p : Nat) := v=«rav-nahman-b-yitzhak» ∧ (t ∨ p≤x)

theorem criterion (v p : Nat) :
    (test «rav-nahman-b-yitzhak» True v p ∧ test «rav-nahman-b-yitzhak» False v p) ↔ p≤v := by
  simp [test] at * <;> grind

theorem boundary (v p k : Nat) (h : ¬test «rav-nahman-b-yitzhak» False v p) :
    test «rav-nahman-b-yitzhak» False (v+k) p ↔ 0<p-v ∧ p-v≤k := by
  simp [test] at * <;> grind

end Talmud.UnsignedBetrothalValue
