import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63a:1. The flag says the seller wrote the boundary as the line halving the field; the numbers are the field and the share in kavs. With the halving line he receives half; otherwise nine kavs. The field size 40 is an example. Rav Yeimar bar Shelemya says Abaye explained the matter to him; the nine kavs do not depend on the field’s size (100 is an example). -/
namespace Talmud.BoundaryHalfOrNineKavs
open Catalog

def words : List String := ["ולא", "היא", "דאמר", "רב", "יימר", "בר", "שלמיה", "לדידי", "מפרשא", "לי", "מיניה", "דאביי", "בין", "מצר", "ארעא", "דמינה", "פלגא", "ובין", "מצר", "ארעא", "דמינה", "פסיקא", "אי", "א\"ל", "אלין", "מצרנהא", "פלגא", "לא", "א\"ל", "אלין", "מצרנהא", "תשעה", "קבין:"]

abbrev share (wroteHalf : Bool) (field : Nat) : Nat := if wroteHalf then field / 2 else 9
abbrev explainedBy (p : Person) : Person := if p = «rav-yeimar-b-shelemya» then «abaye» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 2).take 5 = ["דאמר", "רב", "יימר", "בר", "שלמיה"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 3 = ["אלין", "מצרנהא", "פלגא"]) ∧
    (share true 40 = 20 ∧ share false 40 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["מפרשא", "לי", "מיניה", "דאביי"]) ∧
    (explainedBy «rav-yeimar-b-shelemya» = «abaye» ∧ share false 100 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoundaryHalfOrNineKavs
