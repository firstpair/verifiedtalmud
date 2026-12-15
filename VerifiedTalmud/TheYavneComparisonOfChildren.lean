import VerifiedTalmud.Catalog
/-! 50a:15. Use the exposition identified in the aligned mishna. Model only the common time condition at the father’s death. Use the first instant at which death has occurred as the threshold. Assume other eligibility conditions unchanged. -/
namespace Talmud.TheYavneComparisonOfChildren
open Catalog

def words : List String := ["זה", "מדרש", "דרש", "ר\"א", "לפני", "חכמים", "כו':"]

abbrev inheritanceOpen (death nowTime : Nat) := death ≤ nowTime
abbrev estateSupport (death nowTime : Nat) := inheritanceOpen death nowTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 0).take 6 = ["זה", "מדרש", "דרש", "ר\"א", "לפני", "חכמים"]) ∧
    (estateSupport d t → inheritanceOpen d t) := by
  refine ⟨by decide, ?_⟩
  exact fun h => h

theorem consequence (d t k : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 2).take 5 = ["דרש", "ר\"א", "לפני", "חכמים", "כו':"]) ∧
    ((¬ inheritanceOpen d t ∧ estateSupport d (t+k)) ↔ t < d ∧ d ≤ t+k) := by
  refine ⟨by decide, ?_⟩
  unfold estateSupport inheritanceOpen; omega

end Talmud.TheYavneComparisonOfChildren
