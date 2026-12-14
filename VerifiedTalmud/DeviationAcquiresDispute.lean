import VerifiedTalmud.Catalog
/-! 6b:9. The first flag marks that both reach the same outcome, the second that the disagreement concerns deviation from the Torah’s instruction; the Gemara concludes it is only the theoretical question. The first flag marks a deviation, the second that the ruling follows Abaye, for whom it takes effect; on Rava’s view (second flag false) it does not. -/
namespace Talmud.DeviationAcquiresDispute
open Catalog

def words : List String := ["אלא", "כי", "קא", "מיפלגי", "אביי", "ורבא", "בשינוי", "קונה"]

abbrev theoretical (sameOutcome aboutDeviation : Bool) := sameOutcome && aboutDeviation
abbrev deviationTakesEffect (deviated followsAbaye : Bool) := deviated && followsAbaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["אביי", "ורבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אלא", "כי", "קא", "מיפלגי", "אביי", "ורבא"]) ∧
    (theoretical true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 2 = ["בשינוי", "קונה"]) ∧
    (deviationTakesEffect true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DeviationAcquiresDispute
