import VerifiedTalmud.Catalog
/-! 50a:1. The flags mark that it was a bull and that it was slaughtered. The slaughtered animal is still called a bull. The flags mark that the whole is removed and that the sacrificial parts were burned. He removes all of it, whatever was burned. -/
namespace Talmud.TheWholeBullRemoved
open Catalog

def words : List String := ["איתיביה", "רבי", "יצחק", "נפחא", "לר'", "אמי", "(ויקרא", "ד,", "יב)", "והוציא", "את", "כל", "הפר", "שיוציא", "את", "כולו"]

abbrev calledBull (wasBull slaughtered : Bool) : Bool := wasBull
abbrev removesAll (whole partsBurned : Bool) : Bool := whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 2).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 4 = ["והוציא", "את", "כל", "הפר"]) ∧
    (calledBull true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 3 = ["שיוציא", "את", "כולו"]) ∧
    (removesAll true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheWholeBullRemoved
