import VerifiedTalmud.Catalog
/-! 41a:11. The cited clauses each include the preposition meaning “from”, twice with the conjunction attached. The model counts the two surface forms together. The listed grounds are age, illness and foul odor. Passing this test only rules out these three grounds. -/
namespace Talmud.ThreeExclusionsFromTheFlock
open Catalog

def words : List String := ["והזקן", "והחולה", "והמזוהם:", "מנהני", "מילי", "דתנו", "רבנן", "(ויקרא", "א,", "ב)", "מן", "הצאן", "ומן", "הכשבים", "ומן", "העזים", "פרט", "לזקן", "ולחולה", "ולמזוהם"]

abbrev exclusions (old sick foul : Bool) := old || sick || foul

theorem textualCase  :
    ((words.drop 10).take 6 = ["מן", "הצאן", "ומן", "הכשבים", "ומן", "העזים"]) ∧
    ((words.filter (fun w => w == "מן" || w == "ומן")).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Bool) :
    ((words.drop 16).take 4 = ["פרט", "לזקן", "ולחולה", "ולמזוהם"]) ∧
    (exclusions a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeExclusionsFromTheFlock
