import VerifiedTalmud.Catalog
/-! 8b:2. A true flag marks the proposal to apply both. Choosing a single favorable death is the alternative to the rejected proposal. -/
namespace Talmud.ChooseOneDeath
open Catalog

def words : List String := ["וכי", "תימא", "לעביד", "בה", "תרתי", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]

abbrev accepted (both : Bool) := !both

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 9).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 2).take 3 = ["לעביד", "בה", "תרתי"]) ∧
    (accepted b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 20).take 4 = ["ברור", "לו", "מיתה", "יפה"]) ∧
    (accepted false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChooseOneDeath
