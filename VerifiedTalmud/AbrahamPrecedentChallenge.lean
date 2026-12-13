import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 28b:4. Rav Yosef challenges deriving a rule from Abraham. Rava cites a tannaitic use of his conduct for promptness.
MODEL: Test a universal objection against an accepted example. Do not infer that every ancestral act binds later practice.
-/
namespace Talmud.AbrahamPrecedentChallenge
open Catalog

def test (v : Person) (generalBan precedent prayer : Prop) := v=«rav-yosef-b-chiyya» ∧ (generalBan → ¬prayer ∧ ¬precedent) ∨ v=«rava» ∧ precedent

theorem criterion (g p a : Prop) :
    test «rav-yosef-b-chiyya» g p a ∧ test «rava» g p a ↔ ¬g ∧ p := by
  simp [test,«rav-yosef-b-chiyya»,«rava»] at * <;> grind

theorem boundary (g p : Prop) :
    test «rav-yosef-b-chiyya» g p False ∧ test «rav-yosef-b-chiyya» g p True ∧ test «rava» g p False ↔ p ∧ ¬g := by
  simp [test,«rav-yosef-b-chiyya»,«rava»] at * <;> grind

end Talmud.AbrahamPrecedentChallenge
