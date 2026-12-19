import VerifiedTalmud.Catalog
/-! 4:3:2. Thus. Fourth row. -/
namespace Talmud.FourthRowInCourt
open Catalog

def words : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתָה.", "עַל", "הָרוֹבֶד", "הָרְבִיעִי", "שֶׁבָּעֲזָרָה."]

abbrev row4985 : Nat := 4

theorem textualCase  :
    ((words.drop 1).take 2 = ["כֵּינִי", "מַתְנִיתָה."]) ∧
    (row4985 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["עַל", "הָרוֹבֶד", "הָרְבִיעִי", "שֶׁבָּעֲזָרָה."]) ∧
    (row4985 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourthRowInCourt
