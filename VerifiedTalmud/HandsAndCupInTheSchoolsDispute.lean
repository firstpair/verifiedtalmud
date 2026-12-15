import VerifiedTalmud.Catalog
/-! 52a:16–18. The number is the degree of impurity of the source. Hands are of the second degree, and in ordinary food a second degree makes a third only through liquids. Kinds: 0 a person, 1 a vessel. A vessel does not impart impurity to a person. -/
namespace Talmud.HandsAndCupInTheSchoolsDispute
open Catalog

def paragraph16 : List String := ["ידים", "שניות", "הן", "ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "על", "ידי", "משקין"]
def paragraph17 : List String := ["ובה\"א", "מוזגין", "את", "הכוס", "ואחר", "כך", "נוטלין", "לידים", "שאם", "אתה", "אומר", "נוטלין", "לידים", "תחלה", "גזרה", "שמא", "יטמאו", "משקין", "שבידים", "מחמת", "הכוס", "ויחזרו", "ויטמאו", "את", "הידים"]
def paragraph18 : List String := ["וניטמי", "כוס", "לידים", "אין", "כלי", "מטמא", "אדם"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev defilesHullin (sourceDegree : Nat) (viaLiquid : Bool) : Bool := decide (sourceDegree ≤ 1) || viaLiquid
abbrev canDefile (source target : Nat) : Bool := !(source == 1 && target == 0)

theorem textualCase  :
    ((words.drop 0).take 12 = ["ידים", "שניות", "הן", "ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "על", "ידי", "משקין"]) ∧
    (defilesHullin 2 false = false ∧ defilesHullin 2 true = true ∧ defilesHullin 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 7 = ["וניטמי", "כוס", "לידים", "אין", "כלי", "מטמא", "אדם"]) ∧
    (canDefile 1 0 = false ∧ canDefile 0 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandsAndCupInTheSchoolsDispute
