import VerifiedTalmud.Catalog
/-! 17b:5–8. Preserve the distinction between a definite status and a stringent treatment of doubt. The corrected report changes both locations. Test the challenge as a conditional revision of the inward case. Leave the final response open. -/
namespace Talmud.LocationPresumptionAndAbayesChallenge
open Catalog

def paragraph5 : List String := ["נמצא", "מן", "הלול", "ולפנים", "ספקו", "טמא", "מן", "הלול", "ולחוץ", "ספקו", "טהור"]
def paragraph6 : List String := ["אתא", "ואמר", "ליה", "לאבוה", "ספקו", "טמא", "אמרת", "לן", "מר", "והא", "אנן", "שחזקתו", "מן", "המקור", "תנן"]
def paragraph7 : List String := ["א\"ל", "אנא", "הכי", "קאמינא", "מן", "הלול", "ולפנים", "ודאי", "טמא", "מן", "הלול", "ולחוץ", "ספקו", "טמא"]
def paragraph8 : List String := ["אמר", "אביי", "מאי", "שנא", "מן", "הלול", "ולחוץ", "דספקו", "טמא", "דדלמא", "שחתה", "ומחדר", "אתא", "מן", "הלול", "ולפנים", "נמי", "אימא", "אזדקרה", "ומעלייה", "אתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
inductive Status where | doubtfulPure | doubtfulImpure | definiteImpure deriving DecidableEq
abbrev initial (inward : Bool) : Status := if inward then .doubtfulImpure else .doubtfulPure
abbrev corrected (inward : Bool) : Status := if inward then .definiteImpure else .doubtfulImpure
abbrev challenged (inward : Bool) := if inward then Status.doubtfulImpure else corrected false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 40).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 10 = ["מן", "הלול", "ולפנים", "ספקו", "טמא", "מן", "הלול", "ולחוץ", "ספקו", "טהור"] ∧
     (words.drop 30).take 10 = ["מן", "הלול", "ולפנים", "ודאי", "טמא", "מן", "הלול", "ולחוץ", "ספקו", "טמא"]) ∧
    (initial i ≠ corrected i ∧ corrected i ≠ .doubtfulPure) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 49).take 4 = ["דדלמא", "שחתה", "ומחדר", "אתא"] ∧
     (words.drop 53).take 8 = ["מן", "הלול", "ולפנים", "נמי", "אימא", "אזדקרה", "ומעלייה", "אתא"]) ∧
    (challenged i ≠ corrected i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LocationPresumptionAndAbayesChallenge
