import VerifiedTalmud.Catalog
/-! 102a:1. Yes. Reeds. -/
namespace Talmud.ReedThicket
open Catalog

def words : List String := ["בגובתא", "דקניא"]

abbrev reeds3939 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בגובתא"]) ∧
    (reeds3939 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דקניא"]) ∧
    (reeds3939 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedThicket
