import VerifiedTalmud.Catalog
/-! 41a:12–14. The first flag marks a time of wrath, the second neglect of a positive commandment such as fringes. The first flag treats fringes as a duty of the person, the second marks a cloak that is itself obligated. Rav Ketina’s cloaks were exempt, so at this stage the rebuke fits only a duty of the person. The following lines revise the inference. -/
namespace Talmud.KetinaAndTheAngel
open Catalog

def paragraph12 : List String := ["ופליגא", "דמלאכא", "דמלאכא", "אשכחי'", "לרב", "קטינא", "דמיכסי", "סדינא", "אמר", "ליה", "קטינא", "קטינא", "סדינא", "בקייטא", "וסרבלא", "בסיתוא", "ציצית", "של", "תכלת", "מה", "תהא", "עליה"]
def paragraph13 : List String := ["אמר", "ליה", "ענשיתו", "אעשה", "אמר", "ליה", "בזמן", "דאיכא", "ריתחא", "ענשינן"]
def paragraph14 : List String := ["אי", "אמרת", "בשלמא", "חובת", "גברא", "הוא", "היינו", "דמחייב", "דלא", "קא", "רמי", "אלא", "אי", "אמרת", "חובת", "טלית", "הוא", "הא", "לא", "מיחייבא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev punished (wrath evadesPositive : Bool) := wrath && evadesPositive
abbrev atFault (dutyOfPerson cloakObligated : Bool) := dutyOfPerson || cloakObligated

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 4).take 4 = ["לרב", "קטינא", "דמיכסי", "סדינא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 28).take 4 = ["בזמן", "דאיכא", "ריתחא", "ענשינן"]) ∧
    (punished true e = e ∧ punished false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 32).take 11 = ["אי", "אמרת", "בשלמא", "חובת", "גברא", "הוא", "היינו", "דמחייב", "דלא", "קא", "רמי"]) ∧
    (atFault true c = true ∧ atFault false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KetinaAndTheAngel
