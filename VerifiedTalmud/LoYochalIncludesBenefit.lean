import VerifiedTalmud.Catalog
/-! 41a:21–22. The first flag marks a prohibition stated as “shall not eat”, the second an explicit allowance in the verse. Such a prohibition includes benefit. Rabbi Elazar is Rabbi Elazar ben Pedat, the teacher Rabbi Abbahu cites. Only where the verse specifies it, as for a carcass, which may be given to a resident alien. -/
namespace Talmud.LoYochalIncludesBenefit
open Catalog

def paragraph21 : List String := ["דאמר", "רבי", "אבהו", "אמר", "ר'", "אלעזר", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "לא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "במשמע"]
def paragraph22 : List String := ["עד", "שיפרט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבילה", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"]

def words : List String := paragraph21 ++ paragraph22
abbrev benefitForbidden (loYochal explicitAllowance : Bool) := loYochal && !explicitAllowance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 4 = ["דאמר", "רבי", "אבהו", "אמר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 4 = ["אמר", "ר'", "אלעזר", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 7 = ["אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "במשמע"]) ∧
    (benefitForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 6 = ["כדרך", "שפרט", "לך", "בנבילה", "לגר", "בנתינה"]) ∧
    (benefitForbidden l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LoYochalIncludesBenefit
