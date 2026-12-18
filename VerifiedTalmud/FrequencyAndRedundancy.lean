import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FrequencyAndRedundancy
open Catalog

/- SOURCE: Sanhedrin 40b:15–18.
MODELING: Compare Yose's frequent previous-day case with the exceptional immediate report. Assume a strict majority for the former in a finite set of reports and disjoint categories. Measure redundancy alone. -/

def distribution (p : Person) (yesterday : Nat) (nowReports : Nat) (total : Nat) := p=«rabbi-yose-b-chalafta» ∧ total<2*yesterday ∧ yesterday+nowReports≤total

def attribution17 : List String := ["אלא", "אע\"ג", "דלא", "צריך", "רמינן", "עליה", "כדרבי", "שמעון", "בן", "אלעזר", "ה\"נ", "אע\"ג", "דלא", "צריך", "רמינן", "עליה", "כדרבי", "שמעון", "בן", "אלעזר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution17.drop 6).take 5 = ["כדרבי", "שמעון", "בן", "אלעזר", "ה\"נ"]) else
  false

theorem frequencyContrast (yesterday : Nat) (nowReports : Nat) (total : Nat) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (distribution «rabbi-yose-b-chalafta» yesterday nowReports total → nowReports<yesterday ∧ 2*nowReports<total) := by
  refine ⟨by decide, ?_⟩
  unfold distribution at *
  grind

theorem additionalExaminationBurden (yesterday : Nat) (nowReports : Nat) (total : Nat) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (distribution «rabbi-yose-b-chalafta» yesterday nowReports total → 3*nowReports<4*yesterday) := by
  refine ⟨by decide, ?_⟩
  unfold distribution at *
  grind

end Talmud.FrequencyAndRedundancy
