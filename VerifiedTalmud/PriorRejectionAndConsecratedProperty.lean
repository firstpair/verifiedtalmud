import VerifiedTalmud.Catalog
/-! 47a:16. Restrict the contrast to altar animals and property dedicated to Temple maintenance in the city. Reconstruct Rav Yosef’s proposed inference. Assume prior rejection and isolate its persistence as the only remaining obstacle. -/
namespace Talmud.PriorRejectionAndConsecratedProperty
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אף", "אנן", "נמי", "תנינא", "היו", "בה", "קדשים", "קדשי", "מזבח", "ימותו", "קדשי", "בדק", "הבית", "יפדו", "והוינן", "בה", "אמאי", "ימותו", "כיון", "דאיקטול", "הויא", "להו", "כפרה", "וליסקו", "לגבוה", "לאו", "משום", "דאמרינן", "הואיל", "ונדחו", "ידחו"]

abbrev cityDisposition (altar : Bool) := if altar then "left to die" else "redeemed"
abbrev restoredFitness (atoned rejected permanent : Bool) := atoned && !(rejected && permanent)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יוסף"] ∧
     (words.drop 10).take 7 = ["קדשי", "מזבח", "ימותו", "קדשי", "בדק", "הבית", "יפדו"]) ∧
    (cityDisposition false = "redeemed" ∧ cityDisposition true ≠ cityDisposition false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 5 = ["כיון", "דאיקטול", "הויא", "להו", "כפרה"] ∧
     (words.drop 31).take 3 = ["הואיל", "ונדחו", "ידחו"]) ∧
    (restoredFitness true true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriorRejectionAndConsecratedProperty
