import VerifiedTalmud.Catalog
/-! 9a:17–19. A purse lifted on Shabbat is acquired although people do not usually lift one. Rav Kahana, whom he addresses, is not modeled because several sages bear the name. In a sale where the seller said to acquire in the way people do. -/
namespace Talmud.RidingInTown
open Catalog

def paragraph17 : List String := ["אי", "הכי", "רכוב", "בעיר", "מאי", "טעמא", "לא", "קני", "אמר", "רב", "כהנא", "לפי", "שאין", "דרכן", "של", "בני", "אדם", "לרכוב", "בעיר"]
def paragraph18 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "אלא", "מעתה", "הגביה", "ארנקי", "בשבת", "שאין", "דרכן", "של", "בני", "אדם", "להגביה", "ארנקי", "בשבת", "הכי", "נמי", "דלא", "קני", "אלא", "מאי", "דעבד", "עבד", "וקני", "הכא", "נמי", "מאי", "דעבד", "עבד", "וקני"]
def paragraph19 : List String := ["אלא", "במקח", "וממכר", "עסקינן", "דאמר", "ליה", "קני", "כדרך", "שבני", "אדם", "קונין"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev acquires (usualWay inSale : Bool) := usualWay || !inSale

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 21).take 3 = ["רב", "אשי", "לרב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 43).take 4 = ["מאי", "דעבד", "עבד", "וקני"]) ∧
    (acquires u false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 59).take 5 = ["קני", "כדרך", "שבני", "אדם", "קונין"]) ∧
    (acquires u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RidingInTown
