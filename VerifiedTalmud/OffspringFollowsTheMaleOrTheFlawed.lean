import VerifiedTalmud.Catalog
/-! 66b:14–15. Results: 0 follows the father, 1 follows the flawed parent, 2 another rule (the mishna’s later clauses). Examples are a widow married to a High Priest and a divorcée married to an ordinary priest. -/
namespace Talmud.OffspringFollowsTheMaleOrTheFlawed
open Catalog

def paragraph14 : List String := ["מתני׳", "כל", "מקום", "שיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר", "ואיזה", "זו", "זו", "כהנת", "לויה", "וישראלית", "שנשאו", "לכהן", "לוי", "וישראל"]
def paragraph15 : List String := ["וכל", "מקום", "שיש", "קידושין", "ויש", "עבירה", "הולד", "הולך", "אחר", "הפגום", "ואיזה", "זו", "זו", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין"]

def words : List String := paragraph14 ++ paragraph15
abbrev lineage (betrothal transgression : Bool) : Nat := if !betrothal then 2 else if transgression then 1 else 0

theorem textualCase  :
    ((words.drop 1).take 10 = ["כל", "מקום", "שיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר"]) ∧
    (lineage true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 10 = ["וכל", "מקום", "שיש", "קידושין", "ויש", "עבירה", "הולד", "הולך", "אחר", "הפגום"]) ∧
    (lineage true true = 1 ∧ lineage false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringFollowsTheMaleOrTheFlawed
