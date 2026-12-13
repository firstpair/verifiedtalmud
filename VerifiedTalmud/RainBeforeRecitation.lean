import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 6b:9. Rav Hisda treats rain before the recitation of the closing-heavens phrase as sufficient to avert that classification.
MODEL: Let r be rain time, c recitation time, and b the challenged classification. Test only a one-way sufficient condition. Do not infer the converse about late rain.
-/
namespace Talmud.RainBeforeRecitation
open Catalog

def test (v : Person) (b : Prop) (r c : Nat) := v=«rav-chisda» ∧ ((r<c → ¬b))

theorem criterion (r c : Nat) :
    test «rav-chisda» True r c ∧ test «rav-chisda» False r c ↔ c≤r := by
  simp [test] at * <;> grind

theorem boundary (r c k : Nat) :
    test «rav-chisda» True (r+k) c ↔ c-r≤k := by
  simp [test] at * <;> grind

end Talmud.RainBeforeRecitation
