import VerifiedTalmud.Catalog
/-! 49b:18. Yes. Say. -/
namespace Talmud.SaySo
open Catalog

def words : List String := ["אימא"]

abbrev say4659 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אימא"]) ∧
    (say4659 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["אימא"]) ∧
    (say4659 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaySo
