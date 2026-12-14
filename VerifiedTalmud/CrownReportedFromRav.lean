import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59b:7. Record the attribution stated in the paragraph. Rav Shmuel bar bar Ḥana recalls that Rav Yosef had said it explicitly. -/
namespace Talmud.CrownReportedFromRav
open Catalog

def words : List String := ["א\"ל", "רב", "שמואל", "בר", "בר", "חנה", "לרב", "יוסף", "בפירוש", "אמרת", "לן", "משמיה", "דרב", "כלילא", "שרי"]

abbrev source (p : Person) : Option Person := if p = «rav-yosef-b-chiyya» then some «rav» else none
abbrev remindedBy (p : Person) : Option Person := if p = «rav-yosef-b-chiyya» then some «rabbi-shmuel-b-b-hana» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-b-hana» then decide ((words.drop 2).take 4 = ["שמואל", "בר", "בר", "חנה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["לרב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 12).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-b-hana» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["משמיה", "דרב", "כלילא", "שרי"]) ∧
    (source «rav-yosef-b-chiyya» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-b-hana» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["בפירוש", "אמרת", "לן"]) ∧
    (remindedBy «rav-yosef-b-chiyya» = some «rabbi-shmuel-b-b-hana» ∧ source «rav-yosef-b-chiyya» ≠ remindedBy «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrownReportedFromRav
