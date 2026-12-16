import VerifiedTalmud.Catalog
/-! 18a:3–4. For one of the listed pairs, the first piece reduces the outstanding measure by its size in common units. Rabbi Shimon invokes shared fitness for seat impurity. The example uses two equal positive pieces, each half of a common target. -/
namespace Talmud.ACommonMeasureForSeatImpurity
open Catalog

def paragraph3 : List String := ["מתני׳", "הבגד", "והשק", "השק", "והעור", "העור", "והמפץ", "כולן", "מצטרפין", "זה", "עם", "זה"]
def paragraph4 : List String := ["אר\"ש", "מה", "טעם", "מפני", "שהן", "ראוין", "ליטמא", "במושב"]

def words : List String := paragraph3 ++ paragraph4
abbrev joined306 (first second measure : Nat) := measure ≤ first + second

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["אר\"ש"]) else
  false

theorem textualCase (a b m : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 11 = ["הבגד", "והשק", "השק", "והעור", "העור", "והמפץ", "כולן", "מצטרפין", "זה", "עם", "זה"]) ∧
    (joined306 a b m ↔ m - a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold joined306
  omega

theorem consequence (a : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["אר\"ש", "מה", "טעם", "מפני", "שהן", "ראוין", "ליטמא", "במושב"]) ∧
    (0 < a → ¬ joined306 a 0 (2*a) ∧ joined306 a a (2*a)) := by
  refine ⟨by decide, ?_⟩
  unfold joined306
  omega

end Talmud.ACommonMeasureForSeatImpurity
