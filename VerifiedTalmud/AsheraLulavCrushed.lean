import VerifiedTalmud.Catalog
/-! 35a:6. Invalid. Crushed measure. -/
namespace Talmud.AsheraLulavCrushed
open Catalog

def words : List String := ["של", "אשרה", "ושל", "עיר", "הנדחת", "פסול:", "מ\"ט", "כיון", "דלשרפה", "קאי", "כתותי", "מיכתת", "שיעוריה:"]

abbrev valid4750 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["של", "אשרה", "ושל", "עיר", "הנדחת", "פסול:"]) ∧
    (valid4750 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["כיון", "דלשרפה", "קאי", "כתותי", "מיכתת", "שיעוריה:"]) ∧
    (valid4750 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsheraLulavCrushed
