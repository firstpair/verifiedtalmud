import VerifiedTalmud.Catalog
/-! 5a:9. The flag says whether the town is on the border. Towns on the border. -/
namespace Talmud.PermissionForBorderTowns
open Catalog

def words : List String := ["וכי", "מאחר", "דלא", "מהני", "רבה", "בר", "חנה", "רשותא", "דנקט", "למה", "לי", "לעיירות", "העומדים", "על", "הגבולין"]

abbrev effective2687 (borderTown : Bool) : Bool := borderTown

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכי", "מאחר", "דלא", "מהני"]) ∧
    (effective2687 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["לעיירות", "העומדים", "על", "הגבולין"]) ∧
    (effective2687 true = true ∧ effective2687 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermissionForBorderTowns
