import VerifiedTalmud.Catalog
/-! 59b:20. The first term is thirty days, written with a numeral letter in the text, and the second twenty. Let d be the number of days between the two declarations. -/
namespace Talmud.ThirtyAndTwentyDays
open Catalog

def words : List String := ["אמר", "אביי", "ולטעמיה", "דרב", "בא", "אחד", "ואמר", "לה", "הרי", "את", "מקודשת", "לי", "מעכשיו", "ולאחר", "ל'", "יום", "ובא", "אחר", "ואמר", "לה", "הרי", "את", "מקודשת", "לי", "מעכשיו", "ולאחר", "עשרים", "יום"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 3 = ["ולאחר", "עשרים", "יום"]) ∧
    (a = 30 → b = 20 → a - b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 9 = ["בא", "אחד", "ואמר", "לה", "הרי", "את", "מקודשת", "לי", "מעכשיו"]) ∧
    (a = 30 → b = 20 → d < 10 → d + b < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirtyAndTwentyDays
