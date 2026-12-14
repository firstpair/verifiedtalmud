import VerifiedTalmud.Catalog
/-! 129a:8–9. The flag records that it served the function of wood. The same answer is repeated for food offered to an idol. -/
namespace Talmud.FoodServingAsWood
open Catalog

def paragraph8 : List String := ["טומאתה", "לאו", "דאורייתא", "דאי", "סלקא", "דעתך", "דאורייתא", "מצינו", "לאוכלין", "שמטמאין", "טומאה", "חמורה", "כששימש", "מעשה", "עץ", "שימש"]
def paragraph9 : List String := ["אמר", "אביי", "הרי", "אמרו", "תקרובת", "עבודת", "כוכבים", "של", "אוכלין", "מטמאין", "באוהל", "טומאתה", "לאו", "דאורייתא", "דאי", "סלקא", "דעתך", "דאורייתא", "מצינו", "לאוכלין", "שמטמאין", "טומאה", "חמורה", "כששימש", "מעשה", "עץ", "שימש"]

def words : List String := paragraph8 ++ paragraph9
abbrev severe (servedAsWood : Bool) := servedAsWood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["כששימש", "מעשה", "עץ", "שימש"]) ∧
    (severe w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 7 = ["תקרובת", "עבודת", "כוכבים", "של", "אוכלין", "מטמאין", "באוהל"]) ∧
    (severe a = severe b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FoodServingAsWood
