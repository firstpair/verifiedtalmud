import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 18b:1-2. The discussion rejects treating priestly possession as a concession alone in Rabbi Yose’s dispute with Rabbi Meir.
MODEL: Compare exemption under the rejected expansive construction and the possession-based one with Rabbi Meir’s requirement. Track the grant of exemption with e.
-/
namespace Talmud.GiftExemptionConcession
open Catalog

def test (v : Person) (b r e : Prop) := v=«rabbi-yose-b-chalafta» ∧ (e ↔ b ∨ r) ∨ v=«rabbi-meir» ∧ ¬e

theorem criterion (r e : Prop) :
    test «rabbi-yose-b-chalafta» False r e ∧ test «rabbi-meir» False r e ↔ ¬r ∧ ¬e := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»] at * <;> grind

theorem boundary (b r e : Prop) (q : test «rabbi-meir» b r e) :
    ¬test «rabbi-yose-b-chalafta» b r e ∧ test «rabbi-yose-b-chalafta» False r e ↔ b ∧ ¬r := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-meir»] at * <;> grind

end Talmud.GiftExemptionConcession
