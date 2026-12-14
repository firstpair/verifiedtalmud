import VerifiedTalmud.Catalog
/-! 51a:13–15. Only one that resembles the service performed inside the Temple. The first flag marks such a rite, the second a customary one. An animal with a blemish in the eye is fit for the altars of the descendants of Noah, so slaughtering it to an idol is certainly an offering. The exemption concerns an animal lacking a limb, which Rabbi Elazar shows is unfit even for them. -/
namespace Talmud.BlemishedAnimalForAnIdol
open Catalog

def paragraph13 : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "מנין", "לזובח", "בהמה", "בעלת", "מום", "לעבודת", "כוכבים", "שהוא", "פטור", "שנאמר", "(שמות", "כב,", "יט)", "זובח", "לאלהים", "יחרם", "בלתי", "לה'", "לבדו", "לא", "אסרה", "תורה", "אלא", "כעין", "פנים"]
def paragraph14 : List String := ["הוי", "בה", "רבא", "במאי", "אילימא", "בדוקין", "שבעין", "השתא", "לבני", "נח", "חזיא", "לגבוה", "בבמה", "דידהו", "לעבודת", "כוכבים", "מיבעיא"]
def paragraph15 : List String := ["אלא", "במחוסר", "אבר", "וכדרבי", "אלעזר", "דאמר", "ר'", "אלעזר", "מנין", "למחוסר", "אבר", "שהוא", "אסור", "לבני", "נח", "שנאמר", "(בראשית", "ו,", "יט)", "ומכל", "החי", "מכל", "בשר", "שנים", "מכל", "אמרה", "תורה", "הבא", "בהמה", "שחיין", "ראשי", "אברין", "שלה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev forbiddenRite (likeInnerService customary : Bool) := likeInnerService || customary
abbrev liable (slaughtered missingLimb : Bool) := slaughtered && !missingLimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["יוחנן", "מנין", "לזובח", "בהמה"]) else
  if p = «rava» then decide ((words.drop 29).take 4 = ["הוי", "בה", "רבא", "במאי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 49).take 3 = ["וכדרבי", "אלעזר", "דאמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 6 = ["לא", "אסרה", "תורה", "אלא", "כעין", "פנים"]) ∧
    (forbiddenRite false false = false ∧ forbiddenRite true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 3 = ["אלא", "במחוסר", "אבר"]) ∧
    (liable true false = true ∧ liable true true = false ∧ liable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlemishedAnimalForAnIdol
