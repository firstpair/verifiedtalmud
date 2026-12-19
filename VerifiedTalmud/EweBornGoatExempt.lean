import VerifiedTalmud.Catalog
/-! 16b:2–3. The flag says whether some signs; exempt otherwise. Liable. -/
namespace Talmud.EweBornGoatExempt
open Catalog

def paragraph2 : List String := ["רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטורה", "מן", "הבכורה", "ואם", "יש", "בו", "מקצת", "סימנין", "חייב:"]
def paragraph3 : List String := ["גמ׳", "למימרא", "דכיון", "דלא", "נקט", "מרא", "זוזי", "ברשותא", "דמרא", "קיימא"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstborn4846 (someSigns : Bool) : Bool := someSigns

theorem textualCase  :
    ((words.drop 0).take 4 = ["רחל", "שילדה", "מין", "עז"]) ∧
    (firstborn4846 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["ואם", "יש", "בו", "מקצת", "סימנין", "חייב:"]) ∧
    (firstborn4846 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EweBornGoatExempt
