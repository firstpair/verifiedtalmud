import VerifiedTalmud.Catalog
/-! 64b:10–12. The first flag selects Rabbi Meir’s view, the second says the daughter has a younger sister, the third that she is the eldest of all. For Rabbi Meir any daughter with a younger one is called elder. The first flag says he said “until it is Passover”, the second that Passover has arrived, the third that it has ended. “Until Passover” forbids only until it arrives; “until it is Passover” until it ends. -/
namespace Talmud.ElderAndYoungerAmongTwoGroups
open Catalog

def paragraph10 : List String := ["מי", "שיש", "לו", "שתי", "כיתי", "בנות", "וצריכא", "דאי", "אשמעינן", "קמייתא", "בהך", "קאמר", "ר'", "מאיר", "דכיון", "דאיכא", "זוטרא", "מינה", "להך", "גדולה", "קרי", "לה"]
def paragraph11 : List String := ["אבל", "בהא", "אימא", "מודי", "ליה", "לר'", "יוסי", "דקטנה", "להך", "קטנה", "דכולהו", "קרי", "לה", "ואי", "איתמר", "בהא", "בהא", "קאמר", "ר'", "יוסי", "אבל", "בהך", "אימא", "מודי", "ליה", "לר\"מ", "צריכא"]
def paragraph12 : List String := ["למימרא", "דר\"מ", "סבר", "מחית", "איניש", "נפשיה", "לספיקא", "ור'", "יוסי", "סבר", "לא", "מחית", "איניש", "לספיקא", "והאיפכא", "שמעינן", "להו", "דתנן", "הנודר", "עד", "הפסח", "אסור", "עד", "שיגיע", "עד", "שיהא", "פסח", "אסור", "עד", "שיצא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev calledElder (meirView hasYounger isEldest : Bool) := if meirView then hasYounger else isEldest
abbrev stillForbidden (saidUntilItIs arrived ended : Bool) := if saidUntilItIs then !ended else !arrived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 3 = ["קאמר", "ר'", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["לר'", "יוסי", "דקטנה"]) else
  false

theorem textualCase (y e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 8 = ["דכיון", "דאיכא", "זוטרא", "מינה", "להך", "גדולה", "קרי", "לה"]) ∧
    (calledElder true y e = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 67).take 6 = ["הנודר", "עד", "הפסח", "אסור", "עד", "שיגיע"]) ∧
    (stillForbidden s true false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElderAndYoungerAmongTwoGroups
