import VerifiedTalmud.Catalog
/-! 64b:5–6. Yes. One adult and one minor. -/
namespace Talmud.MinorsIncluded
open Catalog

def paragraph5 : List String := ["גמ׳", "הא", "קטנות", "בכלל", "שמעת"]
def paragraph6 : List String := ["מינה", "קידושין", "שאין", "מסורים", "לביאה", "הוו", "קידושין", "הכא", "במאי", "עסקינן", "כשאין", "שם", "אלא", "גדולה", "וקטנה"]

def words : List String := paragraph5 ++ paragraph6
abbrev included3993 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["גמ׳", "הא", "קטנות", "בכלל"]) ∧
    (included3993 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["כשאין", "שם", "אלא", "גדולה", "וקטנה"]) ∧
    (included3993 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsIncluded
