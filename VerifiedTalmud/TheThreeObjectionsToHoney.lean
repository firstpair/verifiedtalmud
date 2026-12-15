import VerifiedTalmud.Catalog
/-! 39b:16. The mixture would spoil, honey is edible raw, and absorbed flavor is detrimental. Track the three proposed grounds only. Even with detrimental flavor fixed, the other two replies are independently needed to dispose of all three grounds in this model. -/
namespace Talmud.TheThreeObjectionsToHoney
open Catalog

def words : List String := ["והדבש:", "דבש", "למאי", "ניחוש", "לה", "אי", "משום", "איערובי", "מיסרא", "סרי", "אי", "משום", "בישולי", "עובדי", "כוכבים", "נאכל", "כמו", "שהוא", "חי", "אי", "משום", "גיעולי", "עובדי", "כוכבים", "נותן", "טעם", "לפגם", "הוא", "ומותר:"]

abbrev concern73 (mixViable rawEdible badTaste : Bool) := mixViable || !rawEdible || !badTaste

theorem textualCase  :
    ((words.drop 5).take 5 = ["אי", "משום", "איערובי", "מיסרא", "סרי"] ∧
     (words.drop 10).take 9 = ["אי", "משום", "בישולי", "עובדי", "כוכבים", "נאכל", "כמו", "שהוא", "חי"] ∧
     (words.drop 19).take 10 = ["אי", "משום", "גיעולי", "עובדי", "כוכבים", "נותן", "טעם", "לפגם", "הוא", "ומותר:"]) ∧
    (concern73 false true true = false ∧ words.count "משום" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m r : Bool) :
    ((words.drop 1).take 4 = ["דבש", "למאי", "ניחוש", "לה"] ∧
     (words.drop 24).take 5 = ["נותן", "טעם", "לפגם", "הוא", "ומותר:"]) ∧
    (concern73 m r true = false ↔ m = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.TheThreeObjectionsToHoney
