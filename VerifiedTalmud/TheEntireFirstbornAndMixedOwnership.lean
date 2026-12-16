import VerifiedTalmud.Catalog
/-! 3a:18. Represent the two shares in common units. In the cited case of a nonviable newborn, absence of an ordinary share leaves the entire positive share intact. In the second case partial ownership introduces an ordinary component. No size threshold beyond positivity is used in this comparison. -/
namespace Talmud.TheEntireFirstbornAndMixedOwnership
open Catalog

def words : List String := ["התם", "כיון", "דלא", "עריבו", "בהו", "חולין", "קרינא", "בהו", "בבהמה", "כל", "בכור", "הכא", "כיון", "דעריבו", "בהו", "חולין", "לא", "קרינא", "בהו", "כל", "בכור"]

abbrev entire117 (sacred ordinary : Nat) := 0 < sacred ∧ sacred = sacred + ordinary

theorem textualCase (s : Nat) :
    ((words.drop 0).take 11 = ["התם", "כיון", "דלא", "עריבו", "בהו", "חולין", "קרינא", "בהו", "בבהמה", "כל", "בכור"]) ∧
    (0 < s → entire117 s 0) := by
  refine ⟨by decide, ?_⟩
  unfold entire117
  omega

theorem consequence (s u : Nat) :
    ((words.drop 11).take 10 = ["הכא", "כיון", "דעריבו", "בהו", "חולין", "לא", "קרינא", "בהו", "כל", "בכור"]) ∧
    (0 < u → ¬ entire117 s u) := by
  refine ⟨by decide, ?_⟩
  unfold entire117
  omega

end Talmud.TheEntireFirstbornAndMixedOwnership
