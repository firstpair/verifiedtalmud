import VerifiedTalmud.Catalog
/-! 6a:14–15. The flag says the gentile already has an animal of his own; only then do the profit reason and the stumbling-block reason give different answers. The flag says the gentile has his own animal; under the stumbling-block reason the sale is barred only when he has none. -/
namespace Talmud.GentileWhoAlreadyOwnsAnAnimal
open Catalog

def paragraph14 : List String := ["איבעיא", "להו", "משום", "הרווחה", "או", "דלמא", "משום", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול"]
def paragraph15 : List String := ["למאי", "נפקא", "מינה", "דאית", "ליה", "בהמה", "לדידיה", "אי", "אמרת", "משום", "הרווחה", "הא", "קא", "מרווח", "ליה", "אי", "אמרת", "משום", "עור", "לא", "תתן", "מכשול", "הא", "אית", "ליה", "לדידיה"]

def words : List String := paragraph14 ++ paragraph15
abbrev barredForProfit (hasOwn : Bool) : Bool := true
abbrev barredForStumbling (hasOwn : Bool) : Bool := !hasOwn

theorem textualCase (a : Bool) :
    ((words.drop 0).take 7 = ["איבעיא", "להו", "משום", "הרווחה", "או", "דלמא", "משום"]) ∧
    (barredForProfit a ≠ barredForStumbling a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 30).take 11 = ["אי", "אמרת", "משום", "עור", "לא", "תתן", "מכשול", "הא", "אית", "ליה", "לדידיה"]) ∧
    (barredForStumbling a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentileWhoAlreadyOwnsAnAnimal
