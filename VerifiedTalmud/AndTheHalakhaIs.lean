import VerifiedTalmud.Catalog
/-! 50a:19. A ruling follows. Yes. -/
namespace Talmud.AndTheHalakhaIs
open Catalog

def words : List String := ["והלכתא"]

abbrev ruling3084 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["והלכתא"]) ∧
    (ruling3084 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["והלכתא"]) ∧
    (ruling3084 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndTheHalakhaIs
