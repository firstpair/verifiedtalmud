import VerifiedTalmud.Catalog

namespace Talmud.FrequencyAndRedundancy
open Catalog

/- SOURCE: Sanhedrin 40b:15–18.
MODELING: Compare Yose's frequent previous-day case with the exceptional immediate report. Assume a strict majority for the former in a finite set of reports and disjoint categories. Measure redundancy alone. -/

def distribution (p : Person) (yesterday : Nat) (nowReports : Nat) (total : Nat) := p=«rabbi-yose-b-chalafta» ∧ total<2*yesterday ∧ yesterday+nowReports≤total

theorem frequencyContrast (yesterday : Nat) (nowReports : Nat) (total : Nat) : distribution «rabbi-yose-b-chalafta» yesterday nowReports total → nowReports<yesterday ∧ 2*nowReports<total := by
  unfold distribution at *
  grind

theorem additionalExaminationBurden (yesterday : Nat) (nowReports : Nat) (total : Nat) : distribution «rabbi-yose-b-chalafta» yesterday nowReports total → 3*nowReports<4*yesterday := by
  unfold distribution at *
  grind

end Talmud.FrequencyAndRedundancy
