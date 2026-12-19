import VerifiedTalmud.Catalog
/-! 3a:1. Burnt offering. Three. -/
namespace Talmud.BurntOfferingThreeExclusions
open Catalog

def words : List String := ["(ויקרא", "ו,", "ב)", "זאת", "תורת", "העולה", "היא", "הרי", "אלו", "שלשה", "מיעוטין"]

abbrev exclusions4513 : Nat := 3

theorem textualCase  :
    ((words.drop 3).take 4 = ["זאת", "תורת", "העולה", "היא"]) ∧
    (exclusions4513 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["הרי", "אלו", "שלשה", "מיעוטין"]) ∧
    (exclusions4513 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurntOfferingThreeExclusions
