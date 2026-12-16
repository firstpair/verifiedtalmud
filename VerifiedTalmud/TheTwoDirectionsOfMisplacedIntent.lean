import VerifiedTalmud.Catalog
/-! 27a:9. The abbreviated discussion invokes Rabbi Yehuda. In the quoted cases the second pair reverses the first pair of location words. Compare the first and final words of each pair separately. This checks the symmetry of the stated cases without inferring equal rulings. -/
namespace Talmud.TheTwoDirectionsOfMisplacedIntent
open Catalog

def words : List String := ["תנן", "חישב", "ליתן", "את", "הניתנין", "למטה", "למעלה", "למעלה", "למטה", "עד", "מידי", "דהוה", "אמחשבת", "הינוח", "ואליבא", "דרבי", "יהודה", "כו'"]

abbrev locations110 := (words.drop 5).take 4
abbrev first110 := locations110.take 2
abbrev second110 := locations110.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["הניתנין", "למטה", "למעלה", "למעלה", "למטה"] ∧
     (words.drop 14).take 3 = ["ואליבא", "דרבי", "יהודה"]) ∧
    (first110.reverse = second110 ∧ first110 ≠ second110) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["למטה", "למעלה", "למעלה", "למטה"]) ∧
    (first110.head? ≠ second110.head? ∧ first110.getLast? ≠ second110.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoDirectionsOfMisplacedIntent
