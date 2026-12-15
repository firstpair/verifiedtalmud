import VerifiedTalmud.Catalog
/-! 30b:8–9. Model the reported classifications of the three examples and group the remaining creased areas together. Restrict the comparison to the face, hands and feet discussed in the baraita. -/
namespace Talmud.TheThreeSurfacesInTheDispute
open Catalog

def paragraph8 : List String := ["ת\"ר", "מים", "שנתגלו", "הרי", "זה", "לא", "ישפכם", "ברשות", "הרבים", "ולא", "ירביץ", "בהן", "את", "הבית", "ולא", "יגבל", "בהן", "את", "הטיט", "ולא", "ישקה", "מהן", "לא", "בהמתו", "ולא", "בהמת", "חבירו", "ולא", "ירחץ", "בהן", "פניו", "ידיו", "ורגליו", "אחרים", "אומרים", "מקום", "שיש", "סירטא", "אסור", "אין", "סירטא", "מותר"]
def paragraph9 : List String := ["אחרים", "היינו", "תנא", "קמא", "איכא", "בינייהו", "גב", "היד", "וגב", "הרגל", "ורומני", "דאפי"]

def words : List String := paragraph8 ++ paragraph9
inductive Surface where | backHand | backFoot | cheek | creased deriving DecidableEq
abbrev firstBar (_s : Surface) := true
abbrev otherBar (s : Surface) := s == .creased
abbrev examples := [Surface.backHand, .backFoot, .cheek]

theorem textualCase (s : Surface) :
    ((words.drop 35).take 7 = ["מקום", "שיש", "סירטא", "אסור", "אין", "סירטא", "מותר"] ∧
     (words.drop 48).take 6 = ["גב", "היד", "וגב", "הרגל", "ורומני", "דאפי"]) ∧
    (firstBar s ≠ otherBar s ↔ s ∈ examples) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Surface) :
    ((words.drop 27).take 6 = ["ולא", "ירחץ", "בהן", "פניו", "ידיו", "ורגליו"] ∧
     (words.drop 35).take 4 = ["מקום", "שיש", "סירטא", "אסור"]) ∧
    (firstBar s = true ∧ otherBar s = true ↔ s = .creased) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheThreeSurfacesInTheDispute
