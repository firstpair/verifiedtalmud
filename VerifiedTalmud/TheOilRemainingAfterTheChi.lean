import VerifiedTalmud.Catalog
/-! 75a:10. The amount used for the mark and the remainder eaten by the priests exhaust the supply when application stays within it. Rav Kahana identifies Greek chi. No numerical dose is supplied. Two different feasible quantities for the mark leave different remainders. -/
namespace Talmud.TheOilRemainingAfterTheChi
open Catalog

def words : List String := ["כיצד", "מושחן", "כמין", "כי", "והשאר", "נאכל", "וכו':", "מאי", "כמין", "כי", "אמר", "רב", "כהנא", "כמין", "כי", "יווני"]

abbrev remainder229 (oil applied : Nat) := oil - applied

theorem textualCase (o a : Nat) :
    ((words.drop 0).take 6 = ["כיצד", "מושחן", "כמין", "כי", "והשאר", "נאכל"]) ∧
    (a ≤ o → a + remainder229 o a = o) := by
  refine ⟨by decide, ?_⟩
  unfold remainder229
  omega

theorem consequence (o a b : Nat) :
    ((words.drop 7).take 9 = ["מאי", "כמין", "כי", "אמר", "רב", "כהנא", "כמין", "כי", "יווני"]) ∧
    (a < b → b ≤ o → remainder229 o b < remainder229 o a) := by
  refine ⟨by decide, ?_⟩
  unfold remainder229
  omega

end Talmud.TheOilRemainingAfterTheChi
