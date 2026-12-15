import VerifiedTalmud.Catalog
/-! 68b:22. The zav or zava examined on the first and the eighth day; the days from the second to the seventh, six days, were not examined. Two examined days and the unexamined remainder from the second to the seventh day make up the eight days of the case. -/
namespace Talmud.ZavExaminedOnTheFirstAndEighthDays
open Catalog

def words : List String := ["איבעיא", "להו", "הזב", "והזבה", "שבדקו", "עצמן", "יום", "ראשון", "ויום", "שמיני", "ומצאו", "טהור", "ושאר", "הימים", "לא", "בדקו"]

abbrev between (a b : Nat) : Nat := b + 1 - a
abbrev total (examined unexamined : Nat) : Nat := examined + unexamined

theorem textualCase (a b : Nat) :
    ((words.drop 4).take 8 = ["שבדקו", "עצמן", "יום", "ראשון", "ויום", "שמיני", "ומצאו", "טהור"]) ∧
    (a = 2 → b = 7 → between a b = 6) := by
  refine ⟨by decide, ?_⟩
  unfold between
  omega

theorem consequence (u : Nat) :
    ((words.drop 12).take 4 = ["ושאר", "הימים", "לא", "בדקו"]) ∧
    (u = between 2 7 → total 2 u = 8) := by
  refine ⟨by decide, ?_⟩
  unfold total between
  omega

end Talmud.ZavExaminedOnTheFirstAndEighthDays
