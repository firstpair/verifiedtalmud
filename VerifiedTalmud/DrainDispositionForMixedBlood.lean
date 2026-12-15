import VerifiedTalmud.Catalog
/-! 79b:5. Measure in common units and count only the amount diverted by this specific mixture rule. Apply only the quoted clause, leaving the ensuing dispute unexplained. -/
namespace Talmud.DrainDispositionForMixedBlood
open Catalog

def words : List String := ["נתערב", "בדם", "הפסולין", "ישפך", "לאמה:", "במאי", "קמיפלגי"]

abbrev diverted (fit unfit : Nat) := if 0 < fit ∧ 0 < unfit then fit + unfit else 0

theorem textualCase (f u : Nat) :
    ((words.drop 0).take 5 = ["נתערב", "בדם", "הפסולין", "ישפך", "לאמה:"]) ∧
    (0 < f → 0 < u → diverted f u = f + u) := by
  refine ⟨by decide, ?_⟩
  intro hf hu; simp [diverted, hf, hu]

theorem consequence (f u : Nat) :
    ((words.drop 0).take 7 = ["נתערב", "בדם", "הפסולין", "ישפך", "לאמה:", "במאי", "קמיפלגי"]) ∧
    (0 < u → u < f → f < diverted f u) := by
  refine ⟨by decide, ?_⟩
  intro hu h; have hf : 0 < f := Nat.lt_trans hu h; simp [diverted, hf, hu]

end Talmud.DrainDispositionForMixedBlood
