import VerifiedTalmud.Catalog
/-! 44a:1. The first flag marks lost collateral, the second the ruling of Shmuel that the collateral acquires the loan. Rabbi Eliezer (the Tanna of the mishna) does not apply that ruling, so the loan is not lost. When the collateral is worth less than the loan, the question is whether Shmuel’s ruling applies; the outcome follows that ruling. -/
namespace Talmud.LostCollateralAndShmuel
open Catalog

def words : List String := ["מאי", "טעמיה", "דרבי", "אליעזר", "אלא", "לאו", "בדלא", "שוי", "שיעור", "זוזי", "ובדשמואל", "קא", "מיפלגי"]

abbrev loanLost (collateralLost followsShmuel : Bool) := collateralLost && followsShmuel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["דרבי", "אליעזר", "אלא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 3 = ["ובדשמואל", "קא", "מיפלגי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["מאי", "טעמיה", "דרבי", "אליעזר"]) ∧
    (loanLost true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אלא", "לאו", "בדלא", "שוי", "שיעור", "זוזי"]) ∧
    (loanLost true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LostCollateralAndShmuel
