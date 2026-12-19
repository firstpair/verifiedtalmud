import VerifiedTalmud.Catalog
/-! 52a:4. Raised. Exploitation. -/
namespace Talmud.HowMuchMayASelaLack
open Catalog

def words : List String := ["גמ׳", "ורמינהי", "עד", "כמה", "תהא", "הסלע", "חסירה", "ויהיה", "בה", "אונאה"]

abbrev asked4010 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "ורמינהי"]) ∧
    (asked4010 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 8 = ["עד", "כמה", "תהא", "הסלע", "חסירה", "ויהיה", "בה", "אונאה"]) ∧
    (asked4010 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowMuchMayASelaLack
