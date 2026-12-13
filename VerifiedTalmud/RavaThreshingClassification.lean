import VerifiedTalmud.Catalog
/-! 75a:5. In Rabbi Yoḥanan’s already dead case, trapping contributes one. The second count depends solely on including extraction as threshing, the point of Rava’s explanation. Without the death stipulation a total of two cannot identify the disputed category. Precisely one of the two additional counts must be present. -/
namespace Talmud.RavaThreshingClassification
open Catalog

def words : List String := ["הצד", "צבי", "וכו':", "ת\"ר", "הצד", "חלזון", "והפוצעו", "אינו", "חייב", "אלא", "אחת", "רבי", "יהודה", "אומר", "חייב", "שתים", "שהיה", "ר'", "יהודה", "אומר", "פציעה", "בכלל", "דישה", "אמרו", "לו", "אין", "פציעה", "בכלל", "דישה", "אמר", "רבא", "מ\"ט", "דרבנן", "קסברי", "אין", "דישה", "אלא", "לגדולי", "קרקע", "וליחייב", "נמי", "משום", "נטילת", "נשמה", "אמר", "רבי", "יוחנן", "שפצעו", "מת"]

def total (thresh life : Bool) := 1 + (if thresh then 1 else 0 : Nat) + (if life then 1 else 0 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 12 = ["הצד", "חלזון", "והפוצעו", "אינו", "חייב", "אלא", "אחת", "רבי", "יהודה", "אומר", "חייב", "שתים"] ∧
     (words.drop 29).take 10 = ["אמר", "רבא", "מ\"ט", "דרבנן", "קסברי", "אין", "דישה", "אלא", "לגדולי", "קרקע"] ∧
     (words.drop 44).take 5 = ["אמר", "רבי", "יוחנן", "שפצעו", "מת"]) ∧
    (total t false = 2 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["אין", "פציעה", "בכלל", "דישה"] ∧
     (words.drop 39).take 5 = ["וליחייב", "נמי", "משום", "נטילת", "נשמה"]) ∧
    (total t l = 2 ↔ t ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.RavaThreshingClassification
