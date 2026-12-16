import VerifiedTalmud.Catalog
/-! 42a:6–7. The first report permits an incline but rules out level ground. The other permits level ground. The comparison assumes water runs away on the incline. A large quantity pools and a small quantity does not. The answer makes collection of water the relevant distinction. -/
namespace Talmud.BakersWaterOnSlopingAndLevelGround
open Catalog

def paragraph6 : List String := ["מי", "תשמישו", "של", "נחתום", "וכו':", "תני", "חדא", "שופכין", "במקום", "מדרון", "ואין", "שופכין", "במקום", "האישבורן", "ותניא", "אידך", "שופכין", "במקום", "האישבורן"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "דנפישי", "דקוו", "הא", "דלא", "נפישי", "דלא", "קוו"]

def words : List String := paragraph6 ++ paragraph7
abbrev permits119 (slope poolsOnLevel : Bool) := slope || !poolsOnLevel

theorem textualCase (s : Bool) :
    ((words.drop 7).take 7 = ["שופכין", "במקום", "מדרון", "ואין", "שופכין", "במקום", "האישבורן"] ∧
     (words.drop 14).take 5 = ["ותניא", "אידך", "שופכין", "במקום", "האישבורן"]) ∧
    (permits119 s true ≠ permits119 s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 21).take 8 = ["הא", "דנפישי", "דקוו", "הא", "דלא", "נפישי", "דלא", "קוו"]) ∧
    (permits119 false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BakersWaterOnSlopingAndLevelGround
