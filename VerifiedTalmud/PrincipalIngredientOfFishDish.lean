import VerifiedTalmud.Catalog
/-! 16b:1. The rejected premise from 16a treats the fish fat as principal and exempt in this dish. Flour is principal, so the cooking described makes a significant dish subject to the prohibition. -/
namespace Talmud.PrincipalIngredientOfFishDish
open Catalog

def words : List String := ["הרסנא", "עיקר", "קמ\"ל", "קמחא", "עיקר"]

abbrev cooking525 (flourPrincipal cookedByGentile : Bool) := flourPrincipal && cookedByGentile

theorem textualCase  :
    ((words.drop 0).take 2 = ["הרסנא", "עיקר"]) ∧
    (cooking525 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["קמ\"ל", "קמחא", "עיקר"]) ∧
    (cooking525 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrincipalIngredientOfFishDish
