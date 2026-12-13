import VerifiedTalmud.Catalog
/-! 11b:15. Abaye identifies two cases of agreement about an arch. Satisfying either the ten-unit height or the three-unit upright requirement alone fails the joint test. Width is left aside. For an arch already at full height with short uprights, the smallest sufficient increase in the uprights is three minus their current measure, keeping the height fixed. -/
namespace Talmud.ArchHeightAndStraightLegs
open Catalog

def words : List String := ["אמר", "אביי", "הכל", "מודים", "אם", "גבוהה", "עשרה", "ואין", "ברגליה", "שלשה", "אי", "נמי", "יש", "ברגליה", "שלשה", "ואין", "גבוהה", "עשרה", "ולא", "כלום"]

def dimensional (height legs : Nat) := 10 ≤ height ∧ 3 ≤ legs

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (h l : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["גבוהה", "עשרה", "ואין", "ברגליה", "שלשה"] ∧
     (words.drop 12).take 6 = ["יש", "ברגליה", "שלשה", "ואין", "גבוהה", "עשרה"]) ∧
    (h < 10 → l < 3 → ¬ dimensional 10 l ∧ ¬ dimensional h 3) := by
  refine ⟨by decide, ?_⟩
  unfold dimensional
  omega

theorem consequence (h l x : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "הכל", "מודים"] ∧
     (words.drop 7).take 3 = ["ואין", "ברגליה", "שלשה"] ∧
     (words.drop 15).take 3 = ["ואין", "גבוהה", "עשרה"]) ∧
    (10 ≤ h → l < 3 → (dimensional h (l+x) ↔ 3-l ≤ x)) := by
  refine ⟨by decide, ?_⟩
  unfold dimensional
  omega

end Talmud.ArchHeightAndStraightLegs
