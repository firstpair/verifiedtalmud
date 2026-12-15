import VerifiedTalmud.Catalog
/-! 100b:20–22. Track only payment under the marriage contract. The express exception mentions one of the first three categories. Group only the unions expressly listed in the closing clause. Their contract result differs from the secondary prohibition. -/
namespace Talmud.TheExpressAilonitCondition
open Catalog

def paragraph20 : List String := ["מתני׳", "הממאנת", "השניה", "והאילונית", "אין", "להן", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות"]
def paragraph21 : List String := ["אם", "מתחלה", "נשאה", "לשם", "אילונית", "יש", "לה", "כתובה"]
def paragraph22 : List String := ["אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לנתין", "ולממזר", "יש", "להם", "כתובה:"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
inductive Group where | refusal | secondary | ailonit | finalList deriving DecidableEq
open Group
abbrev ketuba (g : Group) (aware : Bool) := g = finalList ∨ (g = ailonit ∧ aware = true)

theorem textualCase (g : Group) :
    ((words.drop 1).take 6 = ["הממאנת", "השניה", "והאילונית", "אין", "להן", "כתובה"] ∧
     (words.drop 13).take 8 = ["אם", "מתחלה", "נשאה", "לשם", "אילונית", "יש", "לה", "כתובה"]) ∧
    ((ketuba g true ∧ ¬ ketuba g false) ↔ g = ailonit) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 2 = ["אלמנה", "לכ\"ג"] ∧
     (words.drop 34).take 3 = ["יש", "להם", "כתובה:"]) ∧
    (ketuba finalList a ∧ ¬ ketuba secondary a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheExpressAilonitCondition
