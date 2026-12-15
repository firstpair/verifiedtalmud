import VerifiedTalmud.Catalog
/-! 60a:20. Hold the alternative ground absent and read the first clause as withholding permission in the prior-stain case. Model the two stated alternatives as sufficient in the second clause. The apparent conflict is left open. -/
namespace Talmud.TheStainAttributionObjection
open Catalog

def words : List String := ["איתיביה", "אין", "תולין", "כתם", "בכתם", "השאילה", "חלוקה", "לנכרית", "או", "ליושבת", "על", "הכתם", "הרי", "זו", "תולה", "בה"]

abbrev denial62 (stain : Bool) := !stain
abbrev allowance62 (other stain : Bool) := other || stain

theorem textualCase (s : Bool) :
    ((words.drop 1).take 4 = ["אין", "תולין", "כתם", "בכתם"] ∧
     (words.drop 5).take 11 = ["השאילה", "חלוקה", "לנכרית", "או", "ליושבת", "על", "הכתם", "הרי", "זו", "תולה", "בה"]) ∧
    ((denial62 s = false ∧ allowance62 false s = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 7).take 9 = ["לנכרית", "או", "ליושבת", "על", "הכתם", "הרי", "זו", "תולה", "בה"]) ∧
    (allowance62 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStainAttributionObjection
