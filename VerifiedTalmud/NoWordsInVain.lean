import VerifiedTalmud.Catalog
/-! 5b:2–3. The second flag marks a case where a decree could apply. His reason is that a person does not speak to no purpose. It is reported in Rav’s name by Rabba bar Yosef or by Rav Yeiva bar Yosei; neither reporter is linked. -/
namespace Talmud.NoWordsInVain
open Catalog

def paragraph2 : List String := ["מהו", "דתימא", "טעמא", "דרבי", "מאיר", "התם", "דגזר", "פחות", "מבן", "חודש", "אטו", "בן", "חודש", "אבל", "הכא", "דליכא", "למיגזר", "אימא", "לא", "קמ\"ל", "טעמא", "דרבי", "מאיר", "דאין", "אדם", "מוציא", "דבריו", "לבטלה", "לא", "שנא", "הכא", "ול\"ש", "הכא"]
def paragraph3 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רבה", "בר", "יוסף", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "ייבא", "בר", "יוסי", "אמר", "רב", "המקדיש", "בהמת", "חבירו", "נותן", "דמיה", "כמאן", "כרבי", "מאיר"]

def words : List String := paragraph2 ++ paragraph3
abbrev paysValue (meir decreePossible : Bool) := meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["דרבי", "מאיר"]) else
  if p = «rav» then decide ((words.drop 40).take 3 = ["אמר", "רב", "ואמרי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 5 = ["דאין", "אדם", "מוציא", "דבריו", "לבטלה"]) ∧
    (paysValue true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 5 = ["המקדיש", "בהמת", "חבירו", "נותן", "דמיה"] ∧
     (words.drop 57).take 2 = ["כרבי", "מאיר"]) ∧
    (paysValue m d = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.NoWordsInVain
