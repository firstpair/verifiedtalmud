import VerifiedTalmud.Catalog
/-! 124a:10–11. Contrast the numerical tests for the two kinds of breakage in whole handbreadths. Assume this is the largest piece. Compare the predicates on integer measures independently of which form of breakage calls for each. -/
namespace Talmud.FourHandbreadthsAndTheMajorityTest
open Catalog

def paragraph10 : List String := ["טעמא", "דאיכא", "שיריו", "ד'", "הא", "ליכא", "שיריו", "ד'", "טהור"]
def paragraph11 : List String := ["אמרי", "התם", "דצלקיה", "מצלק", "הכא", "דעבדיה", "גיסטרא"]

def words : List String := paragraph10 ++ paragraph11
abbrev byHeight (piece : Nat) : Prop := 4 ≤ piece
abbrev byMajority (piece total : Nat) : Prop := total < 2 * piece

theorem textualCase (t : Nat) :
    ((words.drop 0).take 9 = ["טעמא", "דאיכא", "שיריו", "ד'", "הא", "ליכא", "שיריו", "ד'", "טהור"] ∧
     (words.drop 10).take 6 = ["התם", "דצלקיה", "מצלק", "הכא", "דעבדיה", "גיסטרא"]) ∧
    (byHeight 4 ∧ ¬ byMajority 4 t ↔ 8 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold byHeight byMajority
  omega

theorem consequence (p : Nat) :
    ((words.drop 10).take 6 = ["התם", "דצלקיה", "מצלק", "הכא", "דעבדיה", "גיסטרא"]) ∧
    (byHeight p ↔ byMajority p 7) := by
  refine ⟨by decide, ?_⟩
  unfold byHeight byMajority
  omega

end Talmud.FourHandbreadthsAndTheMajorityTest
