import VerifiedTalmud.Catalog
/-! 7b:15. Read as tissa, “you shall not bear”, it addresses the judges (modeled as 1). Rav Kahana is left unnamed by the project’s convention. Read as tassi, “you shall not deliver”, it addresses the litigants and witnesses (modeled as 2). -/
namespace Talmud.DoNotBearOrDeliverAFalseReport
open Catalog

def words : List String := ["רב", "כהנא", "אמר", "מהכא", "(שמות", "כג,", "א)", "מלא", "תשא", "לא", "תשיא"]

abbrev addressee (readTassi : Bool) : Nat := if readTassi then 2 else 1

theorem textualCase  :
    ((words.drop 7).take 2 = ["מלא", "תשא"]) ∧
    (addressee false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["לא", "תשיא"]) ∧
    (addressee true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotBearOrDeliverAFalseReport
