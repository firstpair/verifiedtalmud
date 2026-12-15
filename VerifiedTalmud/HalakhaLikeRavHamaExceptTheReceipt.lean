import VerifiedTalmud.Catalog
/-! 7b:4. Case 0 is the receipt, the other numbers the remaining cases of the discussion. The halakha follows Rav Ḥama in all of them except the receipt. Ravina is left unnamed, since the text does not settle which Ravina. The flags mark a receipt signed by witnesses and witnesses presumed to be liars. Witnesses are not presumed to lie, so the signed receipt stands. -/
namespace Talmud.HalakhaLikeRavHamaExceptTheReceipt
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרבינא", "הלכתא", "מאי", "אמר", "ליה", "בכולהו", "הלכתא", "כרב", "חמא", "לבר", "מתברא", "דסהדי", "בשקרי", "לא", "מחזקינן"]

abbrev followsHama (case : Nat) : Bool := case != 0
abbrev receiptValid (signedByWitnesses presumedLiars : Bool) : Bool := signedByWitnesses && !presumedLiars

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-hama» then decide ((words.drop 13).take 2 = ["כרב", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 11).take 4 = ["בכולהו", "הלכתא", "כרב", "חמא"]) ∧
    (followsHama 0 = false ∧ followsHama 1 = true ∧ followsHama 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 17).take 4 = ["דסהדי", "בשקרי", "לא", "מחזקינן"]) ∧
    (receiptValid true false = true ∧ receiptValid s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalakhaLikeRavHamaExceptTheReceipt
