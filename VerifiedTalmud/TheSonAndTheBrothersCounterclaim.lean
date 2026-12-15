import VerifiedTalmud.Catalog
/-! 25b:4–5. The coordinates record designation and continuation of service. The son occupies the father’s position in both examples and the brother in neither. Hold the other conditions of levirate marriage fixed. The brother’s example presupposes absence of a son. -/
namespace Talmud.TheSonAndTheBrothersCounterclaim
open Catalog

def paragraph4 : List String := ["ומה", "ראית", "לרבות", "את", "הבן", "ולהוציא", "את", "האח", "מרבה", "אני", "הבן", "שכן", "קם", "תחת", "אביו", "ליעידה", "ולעבד", "עברי"]
def paragraph5 : List String := ["אדרבה", "מרבה", "אני", "את", "האח", "שכן", "קם", "תחת", "אחיו", "לייבום", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]

def words : List String := paragraph4 ++ paragraph5
abbrev levirateGround (son brother : Bool) := brother && !son
abbrev parallels (son : Bool) := (son,son)

theorem textualCase  :
    ((words.drop 8).take 10 = ["מרבה", "אני", "הבן", "שכן", "קם", "תחת", "אביו", "ליעידה", "ולעבד", "עברי"]) ∧
    (parallels true = (true,true) ∧ parallels false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 28).take 12 = ["כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]) ∧
    (levirateGround true b = false ∧ levirateGround false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheSonAndTheBrothersCounterclaim
