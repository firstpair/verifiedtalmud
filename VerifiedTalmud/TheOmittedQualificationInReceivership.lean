import VerifiedTalmud.Catalog
/-! 2b:18. The proposed proof assumes a prohibition would have been mentioned in the receivership clause. The flag tracks support from silence alone. The stated firstborn exemption is held fixed. Without the expectation of an explicit warning, the inference to permission fails. -/
namespace Talmud.TheOmittedQualificationInReceivership
open Catalog

def words : List String := ["תא", "שמע", "והנותן", "לו", "בקבלה", "ולא", "קתני", "אע\"פ", "שאינו", "רשאי"]

abbrev infer318 (wouldMention omitted : Bool) := wouldMention && omitted

theorem textualCase (w : Bool) :
    ((words.drop 0).take 10 = ["תא", "שמע", "והנותן", "לו", "בקבלה", "ולא", "קתני", "אע\"פ", "שאינו", "רשאי"]) ∧
    (infer318 w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 2).take 8 = ["והנותן", "לו", "בקבלה", "ולא", "קתני", "אע\"פ", "שאינו", "רשאי"]) ∧
    (infer318 false true = false ∧ infer318 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOmittedQualificationInReceivership
