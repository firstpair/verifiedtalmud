import VerifiedTalmud.Catalog
/-! 76a:16. Hardness, thickness and color each introduce an affirmative and a negative classification. The predicate recurs in all six. The last contrast negates the color term itself before also negating the predicate. The earlier pairs use separate adjectives. -/
namespace Talmud.ThreeContrastsAtTheSinewJunction
open Catalog

def words : List String := ["אשוני", "הוו", "צומת", "הגידים", "רכיכי", "לא", "הוו", "צומת", "הגידים", "אלימי", "הוו", "צומת", "הגידים", "קטיני", "לא", "הוו", "צומת", "הגידים", "חוורי", "הוו", "צומת", "הגידים", "לא", "חוורי", "לא", "הוו", "צומת", "הגידים"]

abbrev last153 := words.drop 22
abbrev occurrences153 (w : String) := (words.filter (· == w)).length

theorem textualCase  :
    ((words.drop 0).take 9 = ["אשוני", "הוו", "צומת", "הגידים", "רכיכי", "לא", "הוו", "צומת", "הגידים"] ∧
     (words.drop 9).take 9 = ["אלימי", "הוו", "צומת", "הגידים", "קטיני", "לא", "הוו", "צומת", "הגידים"]) ∧
    (occurrences153 "הוו" = 6 ∧ occurrences153 "צומת" = 6 ∧ occurrences153 "הגידים" = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 10 = ["חוורי", "הוו", "צומת", "הגידים", "לא", "חוורי", "לא", "הוו", "צומת", "הגידים"]) ∧
    (occurrences153 "לא" = 4 ∧ occurrences153 "חוורי" = 2 ∧ last153 = ["לא","חוורי","לא","הוו","צומת","הגידים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeContrastsAtTheSinewJunction
