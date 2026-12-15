import VerifiedTalmud.Catalog
/-! 18a:4. In this case the Sages exempt a finder from the oath. Keep the namesakes of Eliezer ben Yaakov unresolved. Encode the two alternatives in the objection. Eliezer ben Yaakov requires the oath here. -/
namespace Talmud.ReturnedLossAndRequiredOath
open Catalog

def words : List String := ["אליבא", "דמאן", "אי", "אליבא", "דרבנן", "הא", "אמרי", "משיב", "אבידה", "הוי", "אי", "אליבא", "דרבי", "אליעזר", "בן", "יעקב", "הא", "אמר", "שבועה", "בעי"]

abbrev oath (eliezersView : Bool) := eliezersView
abbrev treatedAsFinder (eliezersView : Bool) := !eliezersView

theorem textualCase (e : Bool) :
    ((words.drop 2).take 8 = ["אי", "אליבא", "דרבנן", "הא", "אמרי", "משיב", "אבידה", "הוי"]) ∧
    (treatedAsFinder e = true ↔ oath e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 10).take 10 = ["אי", "אליבא", "דרבי", "אליעזר", "בן", "יעקב", "הא", "אמר", "שבועה", "בעי"]) ∧
    (¬ (treatedAsFinder e = true ∧ oath e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ReturnedLossAndRequiredOath
