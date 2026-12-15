import VerifiedTalmud.Catalog
/-! 43a:10–11. Use the permissive view in the question. Only the objection based on lack of maintenance is modeled. Apply the stated inference to compulsory labor or surrender of earnings under the same maintenance assumption. -/
namespace Talmud.SustenanceAndTheDaughtersWages
open Catalog

def paragraph10 : List String := ["אי", "בשאינה", "ניזונת", "מאי", "למימרא", "אפילו", "למ\"ד", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "ה\"מ", "בעבד", "כנעני", "דלא", "כתיב", "ביה", "עמך"]
def paragraph11 : List String := ["אבל", "עבד", "עברי", "דכתיב", "ביה", "(דברים", "טו,", "יג)", "עמך", "לא", "כל", "שכן", "בתו"]

def words : List String := paragraph10 ++ paragraph11
inductive Relation where | canaanite | hebrew | daughter deriving DecidableEq
abbrev barred (r : Relation) (fed : Bool) := r ≠ .canaanite ∧ fed = false

theorem textualCase (r : Relation) :
    ((words.drop 11).take 4 = ["עשה", "עמי", "ואיני", "זנך"] ∧
     (words.drop 15).take 3 = ["ה\"מ", "בעבד", "כנעני"]) ∧
    (¬ barred r false ↔ r = .canaanite) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    ((words.drop 22).take 3 = ["אבל", "עבד", "עברי"] ∧
     (words.drop 30).take 5 = ["עמך", "לא", "כל", "שכן", "בתו"]) ∧
    (barred .hebrew f → barred .daughter f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SustenanceAndTheDaughtersWages
