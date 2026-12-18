import VerifiedTalmud.Catalog
/-! 11a:1–2. Found items from divorce; the flag says whether the minor is a girl. All agree for a girl. -/
namespace Talmud.FoundItemFromDivorceDerivation
open Catalog

def paragraph1 : List String := ["ילפינן", "מציאה", "מגט", "ומר", "סבר", "לא", "ילפינן", "מציאה", "מגט"]
def paragraph2 : List String := ["ואיבעית", "אימא", "בקטנה", "כולי", "עלמא", "לא", "פליגי", "דילפינן", "מציאה", "מגט", "והכא", "בקטן", "קא", "מיפלגי"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquires3163 (girl : Bool) : Bool := girl

theorem textualCase  :
    ((words.drop 0).take 3 = ["ילפינן", "מציאה", "מגט"]) ∧
    (acquires3163 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["ואיבעית", "אימא", "בקטנה", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (acquires3163 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundItemFromDivorceDerivation
