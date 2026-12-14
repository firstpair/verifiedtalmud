import VerifiedTalmud.Catalog
/-! 66a:7–8. A true flag means the condition was made when the money was handed over. Let f be the field’s value and m the money lent, with m no more than f. -/
namespace Talmud.LoanOnFieldAcquisition
open Catalog

def paragraph7 : List String := ["הלוהו", "על", "שדהו:", "אמר", "רב", "הונא", "בשעת", "מתן", "מעות", "קנה", "הכל", "לאחר", "מתן", "מעות", "לא", "קנה", "אלא", "כנגד", "מעותיו", "ורב", "נחמן", "אמר", "אפילו", "לאחר", "מתן", "מעות", "קנה", "הכל"]
def paragraph8 : List String := ["עבד", "רב", "נחמן", "עובדא", "גבי", "ריש", "גלותא", "כשמעתיה", "קרעיה", "רב", "יהודה", "לשטריה", "אמר", "ליה", "ריש", "גלותא", "רב", "יהודה", "קרע", "לשטרך", "אמר", "ליה", "דרדקא", "קרעיה", "גברא", "רבה", "קרעיה", "חזא", "ביה", "טעמא", "וקרעיה"]

def words : List String := paragraph7 ++ paragraph8
abbrev huna (atPayment : Bool) := atPayment
abbrev nachman (_atPayment : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 38).take 1 = ["יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 13 = ["בשעת", "מתן", "מעות", "קנה", "הכל", "לאחר", "מתן", "מעות", "לא", "קנה", "אלא", "כנגד", "מעותיו"] ∧
     (words.drop 22).take 6 = ["אפילו", "לאחר", "מתן", "מעות", "קנה", "הכל"]) ∧
    (huna t ≠ nachman t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m f a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 28).take 12 = ["עבד", "רב", "נחמן", "עובדא", "גבי", "ריש", "גלותא", "כשמעתיה", "קרעיה", "רב", "יהודה", "לשטריה"]) ∧
    (m ≤ f → a = f → b = m → b ≤ a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LoanOnFieldAcquisition
