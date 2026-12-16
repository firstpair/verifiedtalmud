import VerifiedTalmud.Catalog
/-! 153a:1. The preceding page gives a twelve-month interval. Count completed months and interpret descent as possible during that interval. Once the interval has ended, adding any number of months preserves the finality of the ascent in this account. -/
namespace Talmud.TheLastAscentAfterTwelveMonths
open Catalog

def words : List String := ["ונשמתו", "עולה", "ושוב", "אינה", "יורדת"]

abbrev descends479 (elapsed : Nat) := elapsed < 12

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["ונשמתו", "עולה", "ושוב", "אינה", "יורדת"]) ∧
    (¬ descends479 n ↔ 12 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold descends479
  omega

theorem consequence (n d : Nat) :
    ((words.drop 2).take 3 = ["ושוב", "אינה", "יורדת"]) ∧
    (¬ descends479 n → ¬ descends479 (n+d)) := by
  refine ⟨by decide, ?_⟩
  unfold descends479
  omega

end Talmud.TheLastAscentAfterTwelveMonths
