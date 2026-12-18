import VerifiedTalmud.Catalog
/-! 57a:1–2. The flag says whether one inherits. No inheritance, no boundary. -/
namespace Talmud.NoInheritanceNoBoundary
open Catalog

def paragraph1 : List String := ["מאי", "דרוש", "(דברים", "יט,", "יד)", "לא", "תסיג", "גבול", "רעך", "אשר", "גבלו", "ראשונים", "בנחלתך"]
def paragraph2 : List String := ["כל", "שיש", "לו", "נחלה", "יש", "לו", "גבול", "כל", "שאין", "לו", "נחלה", "אין", "לו", "גבול"]

def words : List String := paragraph1 ++ paragraph2
abbrev burialPlace3161 (inherits : Bool) : Bool := inherits

theorem textualCase  :
    ((words.drop 5).take 8 = ["לא", "תסיג", "גבול", "רעך", "אשר", "גבלו", "ראשונים", "בנחלתך"]) ∧
    (burialPlace3161 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 14 = ["כל", "שיש", "לו", "נחלה", "יש", "לו", "גבול", "כל", "שאין", "לו", "נחלה", "אין", "לו", "גבול"]) ∧
    (burialPlace3161 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoInheritanceNoBoundary
