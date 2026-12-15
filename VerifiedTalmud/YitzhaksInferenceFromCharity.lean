import VerifiedTalmud.Catalog
/-! 31b:1. The proposed premise is that returning collateral cannot count as the creditor’s charity without an acquired interest. Granting the premise and the attribution forces the creditor’s acquired interest in this argument. -/
namespace Talmud.YitzhaksInferenceFromCharity
open Catalog

def words : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "שהרהינו", "אצלו", "וקמיפלגי", "בדר'", "יצחק", "דא\"ר", "יצחק", "מנין", "לבעל", "חוב", "שקונה", "משכון", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה", "אם", "אינו", "קונה", "משכון", "צדקה", "מנין", "מכאן", "לבעל", "חוב", "שקונה", "משכון"]

abbrev consistent (owns charity : Bool) := owns || !charity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 2 = ["דא\"ר", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 24).take 6 = ["אם", "אינו", "קונה", "משכון", "צדקה", "מנין"]) ∧
    (consistent false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 3 = ["ולך", "תהיה", "צדקה"] ∧
     (words.drop 30).take 5 = ["מכאן", "לבעל", "חוב", "שקונה", "משכון"]) ∧
    (consistent o true = true → o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.YitzhaksInferenceFromCharity
