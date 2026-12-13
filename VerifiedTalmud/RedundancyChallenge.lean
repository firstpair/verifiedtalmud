import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 10b:15-18. Rav Naḥman’s attribution assumes an existing ban would make the later text redundant. Rav Sheshet reports the alternative need to rebut analogy with redemption.
MODEL: Compare reasons the text could still be needed, not the final attribution.
-/
namespace Talmud.RedundancyChallenge
open Catalog

def test (v : Person) (prior analogy : Prop) := ¬prior ∨ v=«rav-sheshet» ∧ analogy

theorem split (p a : Prop) :
    (test «rav-sheshet» p a ∧ ¬test «rav-nachman-b-yaakov» p a) ↔ p ∧ a := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem recover (p a : Prop) (h : test «rav-sheshet» p a) (k : ¬a) :
    test «rav-nachman-b-yaakov» p a ∧ ¬p := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.RedundancyChallenge
