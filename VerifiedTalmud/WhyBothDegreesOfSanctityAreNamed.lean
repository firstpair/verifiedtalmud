import VerifiedTalmud.Catalog
/-! 101b:16. Distinguish explicit coverage from an inference between classes. The objection asks about redundancy in both directions. Compare closure from the higher class alone with closure from the lower alone. The implications are hypotheses of the objection. -/
namespace Talmud.WhyBothDegreesOfSanctityAreNamed
open Catalog

def words : List String := ["מיתיבי", "(ויקרא", "כא,", "כב)", "לחם", "אלהיו", "מקדשי", "הקדשים", "ומן", "הקדשים", "יאכל", "אם", "נאמרו", "קדשי", "קדשים", "למה", "נאמר", "קדשים", "קלים", "ואם", "נאמרו", "קדשים", "קלים", "למה", "נאמר", "קדשי", "קדשים"]

abbrev explicit70 (high low : Bool) := high && low

theorem textualCase (h : Bool) :
    ((words.drop 11).take 8 = ["אם", "נאמרו", "קדשי", "קדשים", "למה", "נאמר", "קדשים", "קלים"] ∧
     (words.drop 19).take 8 = ["ואם", "נאמרו", "קדשים", "קלים", "למה", "נאמר", "קדשי", "קדשים"]) ∧
    (explicit70 h (!h) = false ∧ explicit70 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (up down : Bool) :
    ((words.drop 6).take 5 = ["מקדשי", "הקדשים", "ומן", "הקדשים", "יאכל"]) ∧
    ((explicit70 true down = true ↔ down = true) ∧ (explicit70 up true = true ↔ up = true)) := by
  refine ⟨by decide, ?_⟩
  cases up <;> cases down <;> decide

end Talmud.WhyBothDegreesOfSanctityAreNamed
