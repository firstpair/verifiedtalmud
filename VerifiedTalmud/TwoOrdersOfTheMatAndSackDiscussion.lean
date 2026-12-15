import VerifiedTalmud.Catalog
/-! 20b:5–6. The sack reading supplies fruit baskets and the mat reading supplies covers for vats. In the first version the mat use needs explanation, in the second the sack use. The final mapping of materials to uses is shared. -/
namespace Talmud.TwoOrdersOfTheMatAndSackDiscussion
open Catalog

def paragraph5 : List String := ["בשלמא", "למאן", "דאמר", "מרזובלי", "של", "שעם", "ושל", "גמי", "חזו", "לכינתא", "דפירי", "של", "שק", "ושל", "ספירא", "חזו", "לגולקי", "וצני", "אלא", "למ\"ד", "מחצלות", "ממש", "בשלמא", "של", "שק", "ושל", "ספירא", "חזו", "לפרסי", "ונפוותא", "אלא", "של", "שעם", "ושל", "גמי", "למאי", "חזו", "חזו", "לנזיאתא"]
def paragraph6 : List String := ["איכא", "דאמרי", "בשלמא", "למ\"ד", "מחצלות", "ממש", "של", "שעם", "ושל", "גמי", "חזו", "לנזיאתא", "של", "שק", "ושל", "ספירא", "חזו", "לפרסי", "ונפוותא", "אלא", "למ\"ד", "מרזובלי", "בשלמא", "של", "שק", "ושל", "ספירא", "חזו", "לגולקי", "וצני", "אלא", "של", "שעם", "ושל", "גמי", "למאי", "חזו", "חזו", "לכינתא", "דפירי"]

def words : List String := paragraph5 ++ paragraph6
inductive UseKind where | fruit | vatCover | containers | sieves deriving DecidableEq
open UseKind
abbrev useFor (mat reeds : Bool) := if mat then (if reeds then vatCover else sieves) else (if reeds then fruit else containers)
abbrev questionedMat (second : Bool) := !second

theorem textualCase  :
    ((words.drop 4).take 7 = ["של", "שעם", "ושל", "גמי", "חזו", "לכינתא", "דפירי"] ∧
     (words.drop 30).take 9 = ["אלא", "של", "שעם", "ושל", "גמי", "למאי", "חזו", "חזו", "לנזיאתא"]) ∧
    (useFor false true = fruit ∧ useFor true true = vatCover) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 39).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 58).take 3 = ["אלא", "למ\"ד", "מרזובלי"] ∧
     (words.drop 76).take 3 = ["חזו", "לכינתא", "דפירי"]) ∧
    (useFor (questionedMat s) true = fruit ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoOrdersOfTheMatAndSackDiscussion
