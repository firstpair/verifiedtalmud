import VerifiedTalmud.Catalog
/-! 11b:6. Each flag represents observance in one year. A single gap defeats the annuality test regardless of the surrounding years. Annuality on a finite record requires annuality in both parts. A finite test alone cannot establish future recurrence. -/
namespace Talmud.AnnualRecurrenceAsAListingCriterion
open Catalog

def words : List String := ["ותנא", "דידן", "מ\"ט", "לא", "קחשיב", "לה", "להאי", "דאיתא", "בכל", "שתא", "ושתא", "קחשיב", "דליתא", "בכל", "שתא", "ושתא", "לא", "קחשיב"]

abbrev listed72 (years : List Bool) := years.all id

theorem textualCase (xs ys : List Bool) :
    ((words.drop 7).take 5 = ["דאיתא", "בכל", "שתא", "ושתא", "קחשיב"] ∧
     (words.drop 12).take 6 = ["דליתא", "בכל", "שתא", "ושתא", "לא", "קחשיב"]) ∧
    (listed72 (xs ++ false :: ys) = false) := by
  refine ⟨by decide, ?_⟩
  simp [listed72]

theorem consequence (xs ys : List Bool) :
    ((words.drop 0).take 6 = ["ותנא", "דידן", "מ\"ט", "לא", "קחשיב", "לה"] ∧
     (words.drop 7).take 5 = ["דאיתא", "בכל", "שתא", "ושתא", "קחשיב"]) ∧
    (listed72 (xs ++ ys) = (listed72 xs && listed72 ys)) := by
  refine ⟨by decide, ?_⟩
  simp [listed72]

end Talmud.AnnualRecurrenceAsAListingCriterion
