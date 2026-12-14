import VerifiedTalmud.Catalog
/-! 40b:17–18. Each flag says that one case has a feature the other lacks. Rabbi Shimon asks why both are written. Each case has something the other lacks. -/
namespace Talmud.TwoVersesEachNeeded
open Catalog

def paragraph17 : List String := ["אמר", "רבי", "שמעון", "אם", "נאמר", "רובע", "למה", "נאמר", "נוגח", "ואם", "נאמר", "נוגח", "למה", "נאמר", "רובע"]
def paragraph18 : List String := ["מפני", "שיש", "ברובע", "שאין", "בנוגח", "ויש", "בנוגח", "שאין", "ברובע"]

def words : List String := paragraph17 ++ paragraph18
abbrev redundant (onlyInFirst onlyInSecond : Bool) := !(onlyInFirst && onlyInSecond)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["אם", "נאמר", "רובע", "למה", "נאמר", "נוגח"]) ∧
    (redundant a b = true ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 9 = ["מפני", "שיש", "ברובע", "שאין", "בנוגח", "ויש", "בנוגח", "שאין", "ברובע"]) ∧
    (redundant true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesEachNeeded
