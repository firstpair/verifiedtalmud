import VerifiedTalmud.Catalog
/-! 42a:10. The numeral pair models the speaker’s rhetorical comparison only. It supplies no independent measurement of scholarship. Assume the comparison is extended linearly for this calculation. Each additional unit then raises the corresponding count by two. -/
namespace Talmud.AshisOneToTwoComparison
open Catalog

def words : List String := ["איכסיף", "אמר", "ליה", "רב", "אשי", "לא", "תתקיף", "לך", "חד", "מינייהו", "כתרי", "מינן"]

abbrev equivalentCount (n : Nat) := 2*n

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["לא", "תתקיף", "לך", "חד", "מינייהו", "כתרי", "מינן"]) ∧
    (equivalentCount 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["חד", "מינייהו", "כתרי", "מינן"]) ∧
    (equivalentCount (n+1) = equivalentCount n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold equivalentCount; omega

end Talmud.AshisOneToTwoComparison
