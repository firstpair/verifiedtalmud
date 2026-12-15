import VerifiedTalmud.Catalog
/-! 6b:1. Assume the loan came entirely from the fund and was repaid in full. Without further gifts the original balance is restored. The passage credits his solicitation with additional gifts. After repayment the balance exceeds its starting level exactly when the gifts are positive. -/
namespace Talmud.YannaiBorrowsAndReplenishesCharity
open Catalog

def words : List String := ["איני", "והא", "רבי", "ינאי", "יזיף", "ופרע", "שאני", "רבי", "ינאי", "דניחא", "להו", "לעניים", "דכמה", "דמשהי", "מעשי", "ומייתי", "להו"]

abbrev balance (fund loan repaid gifts : Nat) := fund - loan + repaid + gifts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (f l : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 4 = ["רבי", "ינאי", "יזיף", "ופרע"]) ∧
    (l ≤ f → balance f l l 0 = f) := by
  refine ⟨by decide, ?_⟩
  unfold balance; omega

theorem consequence (f l g : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 3 = ["דניחא", "להו", "לעניים"] ∧
     (words.drop 14).take 3 = ["מעשי", "ומייתי", "להו"]) ∧
    (l ≤ f → (balance f l l g > f ↔ g > 0)) := by
  refine ⟨by decide, ?_⟩
  unfold balance; omega

end Talmud.YannaiBorrowsAndReplenishesCharity
