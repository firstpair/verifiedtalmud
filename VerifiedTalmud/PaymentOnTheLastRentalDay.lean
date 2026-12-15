import VerifiedTalmud.Catalog
/-! 102b:11–14. Use the redemption comparison as a presumption about payment. False places the burden on the claimant of payment and true on the denier. None denotes a gap in the first comparison alone. The passage introduces a further mishna. -/
namespace Talmud.PaymentOnTheLastRentalDay
open Catalog

def paragraph11 : List String := ["בעו", "מיניה", "מרבי", "ינאי", "שוכר", "אמר", "נתתי", "ומשכיר", "אומר", "לא", "נטלתי", "על", "מי", "להביא", "ראיה"]
def paragraph12 : List String := ["אימת", "אי", "בתוך", "זמנו", "תנינא", "אי", "לאחר", "זמנו", "תנינא", "דתנן", "מת", "האב", "בתוך", "שלשים", "יום", "בחזקת", "שלא", "נפדה", "עד", "שיביא", "ראיה", "שנפדה", "לאחר", "שלשים", "יום", "בחזקת", "שנפדה", "עד", "שיאמרו", "לו", "שלא", "נפדה"]
def paragraph13 : List String := ["לא", "צריכא", "ביומא", "דמשלם", "זמניה", "מי", "עביד", "איניש", "דפרע", "ביומא", "דמשלם", "זמניה", "או", "לא"]
def paragraph14 : List String := ["אמר", "להו", "ר'", "יוחנן", "תניתוה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev presumedPaid (day due : Nat) : Option Bool := if day < due then some false else if due < day then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["מרבי", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 61).take 4 = ["אמר", "להו", "ר'", "יוחנן"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["שוכר", "אמר", "נתתי", "ומשכיר", "אומר", "לא", "נטלתי"] ∧
     (words.drop 16).take 8 = ["אי", "בתוך", "זמנו", "תנינא", "אי", "לאחר", "זמנו", "תנינא"]) ∧
    ((presumedPaid d t = some false ↔ d < t) ∧ (presumedPaid d t = some true ↔ t < d)) := by
  refine ⟨by decide, ?_⟩
  unfold presumedPaid; by_cases h : d < t <;> by_cases g : t < d <;> simp [h,g] <;> omega

theorem consequence (d t : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 5 = ["לא", "צריכא", "ביומא", "דמשלם", "זמניה"] ∧
     (words.drop 61).take 5 = ["אמר", "להו", "ר'", "יוחנן", "תניתוה"]) ∧
    (presumedPaid d t = none ↔ d = t) := by
  refine ⟨by decide, ?_⟩
  unfold presumedPaid; by_cases h : d < t <;> by_cases g : t < d <;> simp [h,g] <;> omega

end Talmud.PaymentOnTheLastRentalDay
