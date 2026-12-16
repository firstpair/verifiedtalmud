import VerifiedTalmud.Catalog
/-! 66b:15. The speaker argues conditionally that Rabbi Yose’s proposed concession would lead to a pitfall. The concession itself is under examination. Exclude the predicted pitfall and apply the contrapositive. The two-person illustration starts here and continues beyond the fragment. -/
namespace Talmud.TheConditionalConcessionInTheDelegationQuestion
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "מודה", "רבי", "יוסי", "באומר", "אמרו", "נפיק", "מינה", "חורבה", "דזימנין", "דאמר", "להו", "לשנים"]

abbrev compatible111 (concedes pitfall : Bool) := !concedes || pitfall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 8 = ["ואי", "סלקא", "דעתך", "מודה", "רבי", "יוסי", "באומר", "אמרו"] ∧
     (words.drop 8).take 3 = ["נפיק", "מינה", "חורבה"]) ∧
    (compatible111 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 7 = ["נפיק", "מינה", "חורבה", "דזימנין", "דאמר", "להו", "לשנים"]) ∧
    (compatible111 c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheConditionalConcessionInTheDelegationQuestion
