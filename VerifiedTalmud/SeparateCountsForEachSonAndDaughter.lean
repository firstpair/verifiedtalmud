import VerifiedTalmud.Catalog
/-! 40a:9. Count only the births to which the cited reading assigns separate obligations. Compare summing by group with first combining the two counts for each category. -/
namespace Talmud.SeparateCountsForEachSonAndDaughter
open Catalog

def words : List String := ["ורבנן", "האי", "מבעי", "ליה", "לחייב", "על", "כל", "בן", "ובן", "ולחייב", "על", "כל", "בת", "ובת"]

abbrev offerings62 (sons daughters : Nat) := sons + daughters

theorem textualCase (s d : Nat) :
    ((words.drop 4).take 10 = ["לחייב", "על", "כל", "בן", "ובן", "ולחייב", "על", "כל", "בת", "ובת"]) ∧
    (offerings62 (s+1) d = offerings62 s d + 1 ∧ offerings62 s (d+1) = offerings62 s d + 1) := by
  refine ⟨by decide, ?_⟩
  unfold offerings62
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 5).take 9 = ["על", "כל", "בן", "ובן", "ולחייב", "על", "כל", "בת", "ובת"]) ∧
    (offerings62 (a+c) (b+d) = offerings62 a b + offerings62 c d) := by
  refine ⟨by decide, ?_⟩
  unfold offerings62
  omega

end Talmud.SeparateCountsForEachSonAndDaughter
