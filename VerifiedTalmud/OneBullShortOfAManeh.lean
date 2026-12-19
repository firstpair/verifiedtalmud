import VerifiedTalmud.Catalog
/-! 107b:5. A maneh is one hundred dinars. Model the individual price test for a vow of one bull, apart from the treatment of an extra animal. With whole dinars two prices of ninety-nine attain the upper bound. Beyond that at least one bull reaches the threshold. -/
namespace Talmud.OneBullShortOfAManeh
open Catalog

def words : List String := ["שור", "במנה", "והביא", "שנים", "במנה", "לא", "יצא", "ואפילו", "זה", "במנה", "חסר", "דינר", "וזה", "במנה", "חסר", "דינר"]

def sufficient (a b : Nat) := 100 ≤ a ∨ 100 ≤ b

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 7 = ["שור", "במנה", "והביא", "שנים", "במנה", "לא", "יצא"]) ∧
    (0 < a → 0 < b → a+b = 100 → ¬ sufficient a b) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem consequence (a b : Nat) :
    ((words.drop 7).take 9 = ["ואפילו", "זה", "במנה", "חסר", "דינר", "וזה", "במנה", "חסר", "דינר"]) ∧
    ((¬ sufficient a b → a+b ≤ 198) ∧ ¬ sufficient 99 99 ∧ (199 ≤ a+b → sufficient a b)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

end Talmud.OneBullShortOfAManeh
