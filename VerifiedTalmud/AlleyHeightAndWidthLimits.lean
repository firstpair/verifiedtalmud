import VerifiedTalmud.Catalog
/-! 11a:2–3. Heights are in cubits. The form of a doorway removes the need. Widths are in cubits. The baraita is read in its plain sense; whether the cornice helps for width is the question the Gemara goes on to discuss. -/
namespace Talmud.AlleyHeightAndWidthLimits
open Catalog

def paragraph2 : List String := ["ת\"ש", "דתניא", "מבוי", "שהוא", "גבוה", "מעשרים", "אמה", "ימעט", "ואם", "יש", "לו", "צורת", "הפתח", "אינו", "צריך", "למעט"]
def paragraph3 : List String := ["אמלתרא", "ברחבו", "מאי", "תא", "שמע", "דתניא", "מבוי", "שהוא", "גבוה", "מעשרים", "אמה", "ימעט", "והרחב", "מעשר", "ימעט", "ואם", "יש", "לו", "צורת", "הפתח", "אינו", "צריך", "למעט", "ואם", "יש", "לו", "אמלתרא", "אינו", "צריך", "למעט"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustLower (height : Nat) (doorwayForm : Bool) : Bool := decide (20 < height) && !doorwayForm
abbrev mustNarrow (width : Nat) (doorwayForm : Bool) : Bool := decide (10 < width) && !doorwayForm

theorem textualCase  :
    ((words.drop 2).take 6 = ["מבוי", "שהוא", "גבוה", "מעשרים", "אמה", "ימעט"]) ∧
    (mustLower 21 false = true ∧ mustLower 21 true = false ∧ mustLower 20 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 3 = ["והרחב", "מעשר", "ימעט"]) ∧
    (mustNarrow 11 false = true ∧ mustNarrow 10 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlleyHeightAndWidthLimits
