import VerifiedTalmud.Catalog
/-! 45b:18–19. A false argument stands for the inference from the closing clause, which treats the period like the time before it. Rava answers with the inference from the opening clause, which gives the opposite result. -/
namespace Talmud.WithinThePeriodInference
open Catalog

def paragraph18 : List String := ["מתיב", "רב", "המנונא", "אחר", "זמן", "הזה", "אע\"פ", "שאמרו", "אין", "אנו", "יודעים", "לשם", "מי", "נדרנו", "לשם", "מי", "הקדשנו", "נדריהם", "נדר", "והקדשן", "הקדש", "הא", "תוך", "זמן", "כלפני", "זמן"]
def paragraph19 : List String := ["אמר", "ליה", "רבא", "אימא", "רישא", "קודם", "הזמן", "הזה", "אע\"פ", "שאמרו", "יודעים", "אנו", "לשם", "מי", "נדרנו", "לשם", "מי", "הקדשנו", "אין", "נדריהם", "נדר", "ואין", "הקדשן", "הקדש", "הא", "תוך", "זמן", "כלאחר", "זמן"]

def words : List String := paragraph18 ++ paragraph19
abbrev likeAfter (fromOpening : Bool) := fromOpening

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["הא", "תוך", "זמן", "כלפני", "זמן"]) ∧
    (likeAfter false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 50).take 5 = ["הא", "תוך", "זמן", "כלאחר", "זמן"]) ∧
    (likeAfter a ≠ likeAfter b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WithinThePeriodInference
