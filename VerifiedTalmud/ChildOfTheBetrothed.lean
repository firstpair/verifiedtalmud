import VerifiedTalmud.Catalog
/-! 69b:12–13. The flag marks a woman rumored to have been with others; Rav’s ruling of mamzer is limited to that case. A woman rumored only with her betrothed. -/
namespace Talmud.ChildOfTheBetrothed
open Catalog

def paragraph12 : List String := ["איתמר", "הבא", "על", "ארוסתו", "בבית", "חמיו", "רב", "אמר", "הולד", "ממזר", "ושמואל", "אמר", "הולד", "שתוקי", "אמר", "רבא", "מסתברא", "מילתיה", "דרב", "דדיימא", "מעלמא", "אבל", "לא", "דיימא", "מעלמא", "בתרא", "דידיה", "שדינן", "ליה"]
def paragraph13 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דקתני", "ילדה", "תאכל", "היכי", "דמי", "אילימא", "דדיימא", "מעלמא", "ילדה", "אמאי", "תאכל", "אלא", "לאו", "מיניה", "דיימא", "ולא", "דיימא", "מעלמא"]

def words : List String := paragraph12 ++ paragraph13
abbrev attributedToGroom (rumoredWithOthers : Bool) := !rumoredWithOthers

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 4 = ["רב", "אמר", "הולד", "ממזר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 4 = ["ושמואל", "אמר", "הולד", "שתוקי"]) else
  if p = «rava» then decide ((words.drop 14).take 3 = ["אמר", "רבא", "מסתברא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["בתרא", "דידיה", "שדינן", "ליה"]) ∧
    (attributedToGroom r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 2 = ["ילדה", "תאכל"]) ∧
    (attributedToGroom false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildOfTheBetrothed
