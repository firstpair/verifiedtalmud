import VerifiedTalmud.Catalog
/-! 27a:3. The flag says whether improper place counts as proper. It should be piggul. -/
namespace Talmud.ImproperPlaceAsProper
open Catalog

def words : List String := ["ואי", "שלא", "במקומו", "כמקומו", "דמי", "האי", "פסול", "פיגול", "הוא"]

abbrev piggul3046 (asProper : Bool) : Bool := asProper

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "שלא", "במקומו", "כמקומו", "דמי"]) ∧
    (piggul3046 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["האי", "פסול", "פיגול", "הוא"]) ∧
    (piggul3046 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImproperPlaceAsProper
