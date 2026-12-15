import VerifiedTalmud.Catalog
/-! 65b:5–6. Model Abaye’s restriction on making the fastening for the first time on Shabbat. Hold the ordinary clothing purpose fixed. Compare allowing and disallowing the separate stratagem of carrying a nut to a child. Its permissibility remains a question. -/
namespace Talmud.CoinFastenerAndTheNutDilemma
open Catalog

def paragraph5 : List String := ["פורפת", "על", "האבן", "כו':", "והאמרת", "רישא", "פורפת", "אמר", "אביי", "סיפא", "אתאן", "למטבע"]
def paragraph6 : List String := ["בעי", "אביי", "אשה", "מהו", "שתערים", "ותפרוף", "על", "האגוז", "להוציא", "לבנה", "קטן", "בשבת"]

def words : List String := paragraph5 ++ paragraph6
abbrev fastening (coin newFastening : Bool) := !(coin && newFastening)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["והאמרת", "רישא", "פורפת", "אמר", "אביי", "סיפא", "אתאן", "למטבע"]) ∧
    (fastening true n ≠ fastening false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (stratagem : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 12 = ["בעי", "אביי", "אשה", "מהו", "שתערים", "ותפרוף", "על", "האגוז", "להוציא", "לבנה", "קטן", "בשבת"]) ∧
    ((fastening false true && stratagem) = stratagem) := by
  refine ⟨by decide, ?_⟩
  cases stratagem <;> decide

end Talmud.CoinFastenerAndTheNutDilemma
