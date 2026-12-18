import VerifiedTalmud.Catalog
/-! 100b:8. The flag says whether his lineage is known. Known lineage, which is missing. -/
namespace Talmud.SeedAfterHim
open Catalog

def words : List String := ["מאי", "טעמא", "אמר", "קרא", "(במדבר", "כה,", "יג)", "והיתה", "לו", "ולזרעו", "אחריו", "בעינן", "זרעו", "מיוחס", "אחריו", "וליכא"]

abbrev priest2646 (lineageKnown : Bool) : Bool := lineageKnown

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאי", "טעמא"]) ∧
    (priest2646 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["בעינן", "זרעו", "מיוחס", "אחריו", "וליכא"]) ∧
    (priest2646 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeedAfterHim
