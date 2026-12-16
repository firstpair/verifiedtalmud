import VerifiedTalmud.Catalog
/-! 12a:16. Model the unused daily lambs in Rabbi Yoḥanan’s explanation using the stock at the start and the count used by the fiscal boundary. Read through the answer on 12b. White figs illustrate a person’s dessert. Supplementary offerings occupy the corresponding role for the altar. -/
namespace Talmud.SurplusLambsAndTheDessertComparison
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "מה", "הן", "מביאין", "מן", "המותרות"]

abbrev reserve268 (stock used : Nat) := stock - used
abbrev comparison268 := [("altar","supplementary offerings"),("person","white figs")]

theorem textualCase (s u : Nat) :
    ((words.drop 3).take 5 = ["מה", "הן", "מביאין", "מן", "המותרות"]) ∧
    (0 < reserve268 s u ↔ u < s) := by
  refine ⟨by decide, ?_⟩
  unfold reserve268
  omega

theorem consequence  :
    ((words.drop 0).take 3 = ["תניא", "נמי", "הכי"] ∧
     (words.drop 6).take 2 = ["מן", "המותרות"]) ∧
    (("altar","supplementary offerings") ∈ comparison268 ∧ ("altar","white figs") ∉ comparison268) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SurplusLambsAndTheDessertComparison
