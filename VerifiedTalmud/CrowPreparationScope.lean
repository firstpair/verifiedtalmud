import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 10b:2-3. Rabbi Yose relays the teaching about a crow used for practice and Rabbi Eliezer gives a general formula.
MODEL: Compare only what follows from the narrow example versus the general statement for blood of slaughter. Lack of coverage is not a ruling of non-susceptibility and the suggested dispute about food intent remains open.
-/
namespace Talmud.CrowPreparationScope
open Catalog

def test (v : Person) (p b c : Prop) := b ∧ (v=«rabbi-yose-b-chalafta» ∧ c ∧ p ∨ v=«rabbi-eliezer-b-hyrcanus»)

theorem criterion (p b c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p b c ∧ ¬test «rabbi-yose-b-chalafta» p b c ↔ b ∧ (¬c ∨ ¬p) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (p b c : Prop) (h : test «rabbi-yose-b-chalafta» p b c) :
    test «rabbi-eliezer-b-hyrcanus» (¬p) b c ∧ ¬test «rabbi-yose-b-chalafta» (¬p) b c ∧ test «rabbi-eliezer-b-hyrcanus» p b (¬c) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.CrowPreparationScope
