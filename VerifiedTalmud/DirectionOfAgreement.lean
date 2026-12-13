import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 53b:4-5. The Gemara rejects reversing Rabbi Shimon’s agreement with Rabbi Yose.
MODEL: Compare compatibility with the cited principle about final words. Leave the irregular-donation condition open for Rabbi Yose.
-/
namespace Talmud.DirectionOfAgreement
open Catalog

def test (v : Person) (finalWord irregular : Prop) := finalWord ∧ (v=«rabbi-yose-b-chalafta» ∨ (v=«shimon-bar-yochai» ∧ irregular))

theorem strict (f i : Prop) :
    test «rabbi-yose-b-chalafta» f i ∧ ¬test «shimon-bar-yochai» f i ↔ f ∧ ¬i := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem transfer (f i : Prop) (h : test «shimon-bar-yochai» f i) :
    test «rabbi-yose-b-chalafta» f i ∧ test «rabbi-yose-b-chalafta» f (¬i) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.DirectionOfAgreement
