import VerifiedTalmud.Catalog
/-! 76b:8–9. The second flag marks the written clause giving the document and every lien in it. Rav Kahana, to whom Rav Ashi reports, is left unlinked. Use 1 is the paper alone, as a stopper for a flask. Use 2 adds the debt. -/
namespace Talmud.SellingADebtDocument
open Catalog

def paragraph8 : List String := ["אמר", "רב", "פפא", "האי", "מאן", "דמזבין", "ליה", "שטרא", "לחבריה", "צריך", "למיכתב", "ליה", "קני", "הוא", "וכל", "שעבודא", "דביה", "אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "כהנא", "ואמרית", "ליה", "טעמא", "דכתב", "ליה", "הכי", "הא", "לא", "כתב", "ליה", "הכי", "לא", "קני"]
def paragraph9 : List String := ["וכי", "לצור", "על", "פי", "צלוחיתו", "הוא", "צריך", "אמר", "לי", "אין", "לצור", "ולצור"]

def words : List String := paragraph8 ++ paragraph9
abbrev buyerAcquires (handedOver wroteClause : Bool) := handedOver && wroteClause
abbrev uses (wroteClause : Bool) : Nat := if wroteClause then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 5 = ["קני", "הוא", "וכל", "שעבודא", "דביה"]) ∧
    (buyerAcquires true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 2 = ["לצור", "ולצור"]) ∧
    (uses w = 1 ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SellingADebtDocument
