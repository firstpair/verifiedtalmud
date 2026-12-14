import VerifiedTalmud.Catalog
/-! 39a:3–4. Let own be the small amount a person does and added the larger amount done to him. A true flag marks one who sanctifies himself and a false flag one who defiles himself. -/
namespace Talmud.LittleBelowMuchAbove
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "(אל)", "תטמאו", "בהם", "ונטמתם", "בם", "אדם", "מטמא", "עצמו", "מעט", "מטמאין", "אותו", "הרבה", "מלמטה", "מטמאין", "אותו", "מלמעלה", "בעולם", "הזה", "מטמאין", "אותו", "לעולם", "הבא"]
def paragraph4 : List String := ["תנו", "רבנן", "(ויקרא", "יא,", "מד)", "והתקדשתם", "והייתם", "קדושים", "אדם", "מקדש", "עצמו", "מעט", "מקדשין", "אותו", "הרבה", "מלמטה", "מקדשין", "אותו", "מלמעלה", "בעולם", "הזה", "מקדשין", "אותו", "לעולם", "הבא"]

def words : List String := paragraph3 ++ paragraph4
abbrev response (sanctifies : Bool) := sanctifies

theorem textualCase (own added : Nat) :
    ((words.drop 7).take 7 = ["אדם", "מטמא", "עצמו", "מעט", "מטמאין", "אותו", "הרבה"]) ∧
    (own < added → 2 * own < own + added) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    ((words.drop 32).take 7 = ["אדם", "מקדש", "עצמו", "מעט", "מקדשין", "אותו", "הרבה"]) ∧
    (response a ≠ response b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LittleBelowMuchAbove
