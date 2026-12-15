import VerifiedTalmud.Catalog
/-! 4a:13–14. The flags mark impurity by touch or carrying and impurity by tent. It imparts by touch and carrying but not by tent. The flags mark that he drank wine and that it was a quarter-log. He is flogged only for the full quarter-log. -/
namespace Talmud.BoneLikeABarleyGrain
open Catalog

def paragraph13 : List String := ["שעורה", "דתנן", "עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]
def paragraph14 : List String := ["גפן", "כדי", "רביעית", "יין", "לנזיר"]

def words : List String := paragraph13 ++ paragraph14
abbrev impartsBy (touchOrCarry tent : Bool) : Bool := touchOrCarry && !tent
abbrev floggedNazirite (drankWine quarterLog : Bool) : Bool := drankWine && quarterLog

theorem textualCase (c t : Bool) :
    ((words.drop 2).take 8 = ["עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]) ∧
    (impartsBy c t = true → t = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (d q : Bool) :
    ((words.drop 10).take 5 = ["גפן", "כדי", "רביעית", "יין", "לנזיר"]) ∧
    (floggedNazirite d q = true → q = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases q <;> decide

end Talmud.BoneLikeABarleyGrain
