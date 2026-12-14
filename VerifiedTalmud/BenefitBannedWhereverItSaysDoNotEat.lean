import VerifiedTalmud.Catalog
/-! 114b:10–11. The first flag says the verse uses “shall not eat”, the second that the verse itself spells out a permitted use. The phrase implies a ban on benefit as well as eating unless the verse says otherwise. Rabbi Elazar, Rabbi Abbahu’s teacher, is rabbi-elazar-b-pedat. For the unslaughtered carcass the verse lets one give it to a resident alien or sell it to a gentile, so benefit is allowed there. -/
namespace Talmud.BenefitBannedWhereverItSaysDoNotEat
open Catalog

def paragraph10 : List String := ["ואין", "לי", "אלא", "באכילה", "בהנאה", "מנין", "כדרבי", "אבהו", "דאמר", "ר'", "אבהו", "א\"ר", "אלעזר", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "לא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "במשמע", "עד", "שיפרוט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבלה", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"]
def paragraph11 : List String := ["דתניא", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך", "תתננה", "ואכלה", "או", "מכור", "לנכרי", "אין", "לי", "אלא", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה", "לגר", "במכירה", "מנין", "ת\"ל", "לגר", "תתננה", "או", "מכור"]

def words : List String := paragraph10 ++ paragraph11
abbrev benefitBanned (saysDoNotEat explicitExemption : Bool) : Bool := saysDoNotEat && !explicitExemption

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 2 = ["כדרבי", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 4 = ["אלעזר", "כל", "מקום", "שנאמר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 7 = ["אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "במשמע"]) ∧
    (benefitBanned true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 8 = ["לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך", "תתננה"]) ∧
    (benefitBanned true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BenefitBannedWhereverItSaysDoNotEat
