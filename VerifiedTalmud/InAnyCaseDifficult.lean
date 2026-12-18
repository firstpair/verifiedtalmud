import VerifiedTalmud.Catalog
/-! 7a:3. Still difficult. Difficult. -/
namespace Talmud.InAnyCaseDifficult
open Catalog

def words : List String := ["מ\"מ", "קשיא"]

abbrev difficult3419 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מ\"מ"]) ∧
    (difficult3419 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["קשיא"]) ∧
    (difficult3419 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InAnyCaseDifficult
