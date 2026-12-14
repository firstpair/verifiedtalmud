import VerifiedTalmud.Catalog
/-! 20b:14–15. Measure in handbreadths. The model treats the stated figures as minimums. The first flag says the object was lifted in order to carry it out. Rabbi Ami reports Rabbi Yoḥanan’s ruling for a change of mind. -/
namespace Talmud.TroughAndIntention
open Catalog

def paragraph14 : List String := ["הא", "איתמר", "עלה", "אמר", "אביי", "הכא", "באבוס", "העומד", "ברשות", "הרבים", "גבוה", "עשרה", "טפחים", "ורוחב", "ארבעה", "וראשו", "נכנס", "לבין", "הפסין", "דזמנין", "דחזי", "ליה", "לאבוס", "דמקלקל", "ואתי", "לתקוניה", "ודרי", "ליה", "לדוולא", "בהדיה", "וקא", "מפיק", "מרשות", "היחיד", "לרשות", "הרבים"]
def paragraph15 : List String := ["וכי", "האי", "גוונא", "מי", "מיחייב", "והאמר", "רב", "ספרא", "אמר", "ר'", "אמי", "אמר", "ר'", "יוחנן", "המפנה", "חפציו", "מזוית", "לזוית", "ונמלך", "עליהן", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]

def words : List String := paragraph14 ++ paragraph15
abbrev trough (height width : Nat) : Bool := decide (10 ≤ height ∧ 4 ≤ width)
abbrev liable (liftedForThis carriedOut : Bool) := liftedForThis && carriedOut

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["אביי"]) else
  if p = «rav-safra» then decide ((words.drop 43).take 1 = ["ספרא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 46).take 1 = ["אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["גבוה", "עשרה", "טפחים", "ורוחב", "ארבעה"]) ∧
    (trough 10 4 = true ∧ trough 9 4 = false ∧ trough 10 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 10 = ["ונמלך", "עליהן", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧
    (liable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TroughAndIntention
