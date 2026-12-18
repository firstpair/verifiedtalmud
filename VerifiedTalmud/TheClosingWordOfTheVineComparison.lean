import VerifiedTalmud.Catalog
/-! 49b:1. Supply the final two words of 49a:22 before this fragment. The two descriptions each begin with the same noun. Compare the two phrases at 49a:22–49b:1 by whitespace. The second has a separate negative word. This checks the phrasing of the baraita. -/
namespace Talmud.TheClosingWordOfTheVineComparison
open Catalog

def words : List String := ["ואינו", "מתקבל:"]

def first1699 := ["דבר","נאה","ומתקבל"]
def second1699 := ["דבר","כעור"] ++ words

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואינו", "מתקבל:"]) ∧
    (first1699.head? = second1699.head? ∧ second1699 = ["דבר","כעור","ואינו","מתקבל:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["ואינו", "מתקבל:"]) ∧
    (second1699.length = first1699.length + 1 ∧ second1699[2]? = some "ואינו") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheClosingWordOfTheVineComparison
