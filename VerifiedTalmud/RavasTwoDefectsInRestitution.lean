import VerifiedTalmud.Catalog
/-! 110a:18. Test only nighttime and divided restitution in the cited case. Passing both checks is a necessary condition. Other requirements are outside this model. -/
namespace Talmud.RavasTwoDefectsInRestitution
open Catalog

def words : List String := ["גופא", "אמר", "רבא", "גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא", "החזירוהו", "חצאין", "לא", "יצא", "מאי", "טעמא", "אשם", "קרייה", "רחמנא"]

abbrev passes (night halves : Bool) := !(night || halves)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא"] ∧
     (words.drop 9).take 4 = ["החזירוהו", "חצאין", "לא", "יצא"]) ∧
    (passes true h = false ∧ passes h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["מאי", "טעמא", "אשם", "קרייה", "רחמנא"]) ∧
    (passes n h = true ↔ n = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

end Talmud.RavasTwoDefectsInRestitution
