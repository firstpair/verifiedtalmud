import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 136a:14. The flags mark writing the transfer first and writing the acquisition first; either order is valid. Rav Kahana, who reports Rav Zevid of Neharde’a’s version, is not linked because the name has several bearers. Only in a record of testimony given before the witnesses. The flags mark a deed of transfer and such a record. -/
namespace Talmud.TransferDeedInEitherOrder
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "אמריתה", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "ואמר", "לי", "אתון", "הכי", "מתניתו", "לה", "אנן", "הכי", "מתנינן", "לה", "אמר", "רבא", "אמר", "רב", "נחמן", "בהקנאה", "אינו", "צריך", "בין", "אקנייה", "וקנינא", "מיניה", "בין", "קנינא", "מיניה", "ואקנייה", "לא", "צריך", "בדוכרן", "פתגמי", "דהוו", "באנפנא", "פליגי:"]

abbrev transferDeedValid (wroteTransferFirst wroteAcquiredFirst : Bool) := wroteTransferFirst || wroteAcquiredFirst
abbrev disputed (isTransferDeed isRecordOfTestimony : Bool) := !isTransferDeed && isRecordOfTestimony

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid-of-nehardea» then decide ((words.drop 6).take 3 = ["דרב", "זביד", "מנהרדעא"]) else
  if p = «rava» then decide ((words.drop 19).take 3 = ["אמר", "רבא", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 3 = ["רב", "נחמן", "בהקנאה"]) else
  false

theorem textualCase (t a : Bool) :
    (inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 10 = ["בין", "אקנייה", "וקנינא", "מיניה", "בין", "קנינא", "מיניה", "ואקנייה", "לא", "צריך"]) ∧
    (transferDeedValid t a = true ↔ t = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 4 = ["בדוכרן", "פתגמי", "דהוו", "באנפנא"]) ∧
    (disputed false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TransferDeedInEitherOrder
