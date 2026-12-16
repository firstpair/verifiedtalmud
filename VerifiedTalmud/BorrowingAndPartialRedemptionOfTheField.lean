import VerifiedTalmud.Catalog
/-! 30b:21. Use the permission to borrow in the treasury case. A loan exactly equal to the uncovered balance suffices. Apply successive partial redemptions in the same monetary unit. Their effect equals one payment of their sum. -/
namespace Talmud.BorrowingAndPartialRedemptionOfTheField
open Catalog

def words : List String := ["ובהקדש", "כו':", "מנא", "ה\"מ", "דת\"ר", "(ויקרא", "כז,", "יג)", "ואם", "גאל", "יגאל", "מלמד", "שלוה", "וגואל", "וגואל", "לחצאין"]

abbrev outstanding150 (due cash loan : Nat) := due - (cash + loan)

theorem textualCase (due cash : Nat) :
    ((words.drop 8).take 3 = ["ואם", "גאל", "יגאל"] ∧
     (words.drop 11).take 3 = ["מלמד", "שלוה", "וגואל"]) ∧
    (cash ≤ due → outstanding150 due cash (due-cash) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding150; omega

theorem consequence (due a b : Nat) :
    ((words.drop 14).take 2 = ["וגואל", "לחצאין"]) ∧
    (outstanding150 (outstanding150 due a 0) b 0 = outstanding150 due (a+b) 0) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding150; omega

end Talmud.BorrowingAndPartialRedemptionOfTheField
