import VerifiedTalmud.Catalog
/-! 103b:1–2. A fifth of the inclusive total is a quarter of the principal. Use integral subunits and compare against whole thresholds. Take a principal of four units per share. The guilt offering is separate from this sum. -/
namespace Talmud.ARepeatedFifthAndThePerutaBoundary
open Catalog

def paragraph1 : List String := ["הרי", "זה", "משלם", "חומש", "על", "חומש", "עד", "שיתמעט", "הקרן", "משוה", "פרוטה"]
def paragraph2 : List String := ["וכן", "בפקדון", "שנאמר", "(ויקרא", "ה,", "כא)", "או", "בפקדון", "או", "בתשומת", "יד", "או", "בגזל", "או", "עשק", "את", "עמיתו", "או", "מצא", "אבידה", "וכחש", "בה", "ונשבע", "על", "שקר", "הרי", "זה", "משלם", "קרן", "וחומש", "ואשם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev next54 (principal : Nat) := principal / 4
abbrev continues (principal peruta : Nat) := peruta ≤ principal

theorem textualCase (n p : Nat) :
    ((words.drop 3).take 8 = ["חומש", "על", "חומש", "עד", "שיתמעט", "הקרן", "משוה", "פרוטה"]) ∧
    (¬ continues (next54 n) p ↔ n < 4*p) := by
  refine ⟨by decide, ?_⟩
  unfold continues next54
  omega

theorem consequence (n : Nat) :
    ((words.drop 11).take 2 = ["וכן", "בפקדון"] ∧
     (words.drop 36).take 6 = ["הרי", "זה", "משלם", "קרן", "וחומש", "ואשם:"]) ∧
    (4*n + next54 (4*n) = 5*n) := by
  refine ⟨by decide, ?_⟩
  unfold next54
  omega

end Talmud.ARepeatedFifthAndThePerutaBoundary
