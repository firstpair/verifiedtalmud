import VerifiedTalmud.Catalog
/-! 93a:9. Hold nonparticipation at the first Passover fixed. Independence makes current eligibility sufficient. Compare the independent rule with a hypothetical rule requiring eligibility on both dates. -/
namespace Talmud.IndependentSecondPassoverDuty
open Catalog

def words : List String := ["במאי", "קמיפלגי", "רבי", "סבר", "שני", "רגל", "בפני", "עצמו", "הוא"]

abbrev duty (independent firstEligible nowEligible : Bool) := nowEligible && (independent || firstEligible)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 9 = ["במאי", "קמיפלגי", "רבי", "סבר", "שני", "רגל", "בפני", "עצמו", "הוא"]) ∧
    (duty true f n = n) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (f n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["שני", "רגל", "בפני", "עצמו", "הוא"]) ∧
    (duty true f n ≠ duty false f n ↔ f = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.IndependentSecondPassoverDuty
