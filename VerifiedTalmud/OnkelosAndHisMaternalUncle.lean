import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:18. Both relations start with Onkelos. Kalonikos is named as father and Titus as his mother’s brother. The story directs the question to Titus and identifies Israel as the answer, distinct from the two speakers. -/
namespace Talmud.OnkelosAndHisMaternalUncle
open Catalog

def words : List String := ["אונקלוס", "בר", "קלוניקוס", "בר", "אחתיה", "דטיטוס", "הוה", "בעי", "לאיגיורי", "אזל", "אסקיה", "לטיטוס", "בנגידא", "אמר", "ליה", "מאן", "חשיב", "בההוא", "עלמא", "אמר", "ליה", "ישראל", "מהו", "לאידבוקי", "בהו", "אמר", "ליה", "מילייהו", "נפישין", "ולא", "מצית", "לקיומינהו", "זיל", "איגרי", "בהו", "בההוא", "עלמא", "והוית", "רישא", "דכתיב", "(איכה", "א,", "ה)", "היו", "צריה", "לראש", "וגו'", "כל", "המיצר", "לישראל", "נעשה", "ראש", "אמר", "ליה", "דיניה", "דההוא", "גברא", "במאי", "א\"ל"]

abbrev father57 := («onkelos»,«kalonikos»)
abbrev uncle57 := («onkelos»,«titus»)
abbrev exchange57 := («onkelos»,«titus»)

def inPassage (p : Person) : Bool :=
  if p = «onkelos» then decide ((words.drop 0).take 1 = ["אונקלוס"]) else
  if p = «kalonikos» then decide ((words.drop 2).take 1 = ["קלוניקוס"]) else
  if p = «titus» then decide ((words.drop 5).take 1 = ["דטיטוס"]) else
  false

theorem textualCase  :
    (inPassage «onkelos» = true ∧
     inPassage «kalonikos» = true ∧
     inPassage «titus» = true ∧
     (words.drop 0).take 6 = ["אונקלוס", "בר", "קלוניקוס", "בר", "אחתיה", "דטיטוס"]) ∧
    (father57.1 = uncle57.1 ∧ father57.2 ≠ uncle57.2 ∧ father57.1 ≠ father57.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «onkelos» = true ∧
     inPassage «kalonikos» = true ∧
     inPassage «titus» = true ∧
     (words.drop 9).take 4 = ["אזל", "אסקיה", "לטיטוס", "בנגידא"] ∧
     (words.drop 15).take 7 = ["מאן", "חשיב", "בההוא", "עלמא", "אמר", "ליה", "ישראל"]) ∧
    (exchange57 = uncle57 ∧ exchange57 ≠ father57 ∧ exchange57.1 ≠ exchange57.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnkelosAndHisMaternalUncle
