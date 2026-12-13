import VerifiedTalmud.Catalog
/-! 21a:13–15. Test suitability for human consumption and suitability for animals separately. The scope dispute changes the result only for food suitable for animals alone. Hold suitability for dogs fixed. Removing human suitability defeats the broader suggestion that someone could eat the meat only under the reading that excludes animals. -/
namespace Talmud.YosefAndTheCalfObjection
open Catalog

def paragraph13 : List String := ["אמר", "לו", "תמה", "אני", "אם", "לא", "יצא", "שכרכם", "בהפסדכם", "שהרי", "אמרה", "תורה", "לכם", "ולא", "לעובדי", "כוכבים", "ואמאי", "הא", "חזי", "למיכל", "מיניה"]
def paragraph14 : List String := ["אמר", "רב", "יוסף", "עגל", "טרפה", "הואי", "והא", "חזי", "לכלבים"]
def paragraph15 : List String := ["תנאי", "היא", "דתניא", "(שמות", "יב,", "טז)", "אך", "אשר", "יאכל", "לכל", "נפש", "הוא", "לבדו", "יעשה", "לכם", "ממשמע", "שנאמר", "לכל", "נפש", "שומע", "אני", "אפילו", "נפש", "בהמה", "במשמע", "כענין", "שנאמר", "(ויקרא", "כד,", "יח)", "ומכה", "נפש", "בהמה", "ישלמנה", "תלמוד", "לומר", "לכם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def serves (human animal includeAnimals : Bool) := human || (animal && includeAnimals)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 3 = ["עגל", "טרפה", "הואי"] ∧
     (words.drop 27).take 3 = ["והא", "חזי", "לכלבים"] ∧
     (words.drop 51).take 4 = ["אפילו", "נפש", "בהמה", "במשמע"]) ∧
    (serves h a true ≠ serves h a false ↔ h = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 4 = ["הא", "חזי", "למיכל", "מיניה"] ∧
     (words.drop 24).take 6 = ["עגל", "טרפה", "הואי", "והא", "חזי", "לכלבים"]) ∧
    (serves true true i ≠ serves false true i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YosefAndTheCalfObjection
