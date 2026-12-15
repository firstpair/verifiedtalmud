import VerifiedTalmud.Catalog
/-! 31b:8–9. The first flag marks Karmanian bulls, the second a black bull among white ones. Rav Ḥisda says his rule that a black one among white is deficient was said of Karmanian bulls only. Uses are numbered 1 for the hide, 2 for the meat, 3 for plowing. A black bull is good for its hide, a red one for its meat, a white one for plowing. -/
namespace Talmud.BullColorsAndTheirUses
open Catalog

def paragraph8 : List String := ["רישא", "קשיא", "לרב", "חסדא", "אמר", "לך", "רב", "חסדא", "כי", "אמרי", "בתורא", "דקרמנאי"]
def paragraph9 : List String := ["ואמר", "רב", "חסדא", "אוכמא", "למשכיה", "סומקא", "לבשריה", "חיורא", "לרדיא", "והאמר", "רב", "חסדא", "אוכמא", "בחיורא", "לקיא", "כי", "אמרי", "בתורא", "דקרמונאי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev deficientRule (karmanian blackAmongWhite : Bool) : Bool := karmanian && blackAmongWhite
abbrev bestUse (black red : Bool) : Nat := if black then 1 else if red then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["כי", "אמרי", "בתורא", "דקרמנאי"]) ∧
    (deficientRule k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 6 = ["אוכמא", "למשכיה", "סומקא", "לבשריה", "חיורא", "לרדיא"]) ∧
    (bestUse true false = 1 ∧ bestUse false true = 2 ∧ bestUse false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullColorsAndTheirUses
