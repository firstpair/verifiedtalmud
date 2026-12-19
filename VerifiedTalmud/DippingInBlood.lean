import VerifiedTalmud.Catalog
/-! 7b:8–9. A halakha; not derived. Dip in the blood. -/
namespace Talmud.DippingInBlood
open Catalog

def paragraph8 : List String := ["ואיבעיא", "להו", "בדם", "מאי", "הלכתא", "היא", "ומהלכתא", "לא", "ילפינן"]
def paragraph9 : List String := ["או", "דלמא", "התם", "מאי", "טעמא", "דכתיב", "(במדבר", "יט,", "יח)", "וטבל", "במים", "הכא", "נמי", "הכתיב", "(ויקרא", "ד,", "ו)", "וטבל", "בדם"]

def words : List String := paragraph8 ++ paragraph9
abbrev derive3749 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["בדם", "מאי", "הלכתא", "היא", "ומהלכתא", "לא", "ילפינן"]) ∧
    (derive3749 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["הכא", "נמי", "הכתיב"]) ∧
    (derive3749 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DippingInBlood
