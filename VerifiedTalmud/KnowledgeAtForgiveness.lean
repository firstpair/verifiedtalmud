import VerifiedTalmud.Catalog
/-! 24b:14–15. Rava reads the verse as requiring that he not know at the moment of atonement, which is the sprinkling. The flags mark blood actually sprinkled and blood in the cup ready for sprinkling. -/
namespace Talmud.KnowledgeAtForgiveness
open Catalog

def paragraph14 : List String := ["נזרק", "הדם", "הבשר", "יאכל:", "ואמאי", "הא", "הויא", "ליה", "ידיעה", "אמר", "רבא", "אמר", "קרא", "(ויקרא", "ה,", "יח)", "והוא", "לא", "ידע", "ונסלח", "לו", "והא", "לא", "הויא", "ליה", "ידיעה", "בשעת", "סליחה:"]
def paragraph15 : List String := ["רבי", "יוסי", "אומר", "אפילו", "הדם", "בכוס", "כו':", "לר'", "יוסי", "אמאי", "יזרק", "הא", "הויא", "ליה", "ידיעה", "בשעת", "סליחה", "אמר", "רבא", "ר'", "יוסי", "סבר", "לה", "כר\"ש", "דאמר", "כל", "העומד", "ליזרק", "כזרוק", "דמי"]

def words : List String := paragraph14 ++ paragraph15
abbrev eaten (knewAtSprinkling : Bool) := !knewAtSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 2 = ["יוסי", "אומר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 7 = ["והא", "לא", "הויא", "ליה", "ידיעה", "בשעת", "סליחה:"]) ∧
    (eaten k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (sprinkled ready : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 5 = ["כל", "העומד", "ליזרק", "כזרוק", "דמי"]) ∧
    ((sprinkled || ready) = true ↔ sprinkled = true ∨ ready = true) := by
  refine ⟨by decide, ?_⟩
  cases sprinkled <;> cases ready <;> decide

end Talmud.KnowledgeAtForgiveness
