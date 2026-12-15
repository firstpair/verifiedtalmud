import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 105a:7. The four entries follow the enumeration from Balaam through Gehazi. Beor occurs in the gloss on the first person. The repeated name Balaam adds no new member. -/
namespace Talmud.TheFourCommonersAndBeor
open Catalog

def words : List String := ["ארבעה", "הדיוטות", "בלעם", "ודואג", "ואחיתופל", "וגחזי:", "בלעם", "בלא", "עם", "דבר", "אחר", "בלעם", "שבלה", "עם", "בן", "בעור", "שבא", "על", "בעיר"]

abbrev roster64 := [«balaam»,«doeg»,«achitofel»,«gechazi»]

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 2).take 1 = ["בלעם"]) else
  if p = «doeg» then decide ((words.drop 3).take 1 = ["ודואג"]) else
  if p = «achitofel» then decide ((words.drop 4).take 1 = ["ואחיתופל"]) else
  if p = «gechazi» then decide ((words.drop 5).take 1 = ["וגחזי:"]) else
  if p = «beor-father-of-balaam» then decide ((words.drop 15).take 1 = ["בעור"]) else
  false

theorem textualCase  :
    (inPassage «balaam» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «beor-father-of-balaam» = true ∧
     (words.drop 0).take 6 = ["ארבעה", "הדיוטות", "בלעם", "ודואג", "ואחיתופל", "וגחזי:"]) ∧
    (roster64.Nodup ∧ roster64.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «balaam» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «beor-father-of-balaam» = true ∧
     (words.drop 9).take 7 = ["דבר", "אחר", "בלעם", "שבלה", "עם", "בן", "בעור"]) ∧
    («beor-father-of-balaam» ∉ roster64 ∧ words.count "בלעם" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourCommonersAndBeor
