import VerifiedTalmud.Catalog
/-! 99b:9–10. Rava gives five on a market day and four on other days. Five if he had no other wine to sell on the market day; if he had, he should have sold it, and the loss is valued at four. The deductions in the next line are not modeled. -/
namespace Talmud.BrokenBarrelOnMarketDay
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "הני", "שקולאי", "דתברו", "חבית'", "דחמרא", "לחנוואה", "ביומא", "דשוקא", "מיזדבנא", "בה'", "בשאר", "יומי", "מיזדבנא", "בארבע", "אהדרו", "ליה", "ביומא", "דשוקא", "מהדרו", "ליה", "חביתא", "דחמרא", "בשאר", "יומי", "מהדרו", "ליה", "ה'"]
def paragraph10 : List String := ["ולא", "אמרן", "אלא", "דלא", "ה\"ל", "חמרא", "לזבוני", "אבל", "ה\"ל", "חמרא", "לזבוני", "הא", "איבעי", "ליה", "לזבוני"]

def words : List String := paragraph9 ++ paragraph10
abbrev owed (hadOtherWine : Bool) : Nat := if hadOtherWine then 4 else 5

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "הני", "שקולאי"]) else
  false

theorem textualCase (m o : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["בשאר", "יומי", "מיזדבנא", "בארבע"]) ∧
    (m = 5 → o = 4 → m - o = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["הא", "איבעי", "ליה", "לזבוני"]) ∧
    (owed false = 5 ∧ owed true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrokenBarrelOnMarketDay
