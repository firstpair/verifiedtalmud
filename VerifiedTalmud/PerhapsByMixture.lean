import VerifiedTalmud.Catalog
/-! 23b:1. Yes. By mixture. -/
namespace Talmud.PerhapsByMixture
open Catalog

def words : List String := ["ודלמא", "ע\"י", "תערובת"]

abbrev mixture3876 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ודלמא"]) ∧
    (mixture3876 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ע\"י", "תערובת"]) ∧
    (mixture3876 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerhapsByMixture
