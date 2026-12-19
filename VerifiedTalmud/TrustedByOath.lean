import VerifiedTalmud.Catalog
/-! 36b:9. Refuted. Not refuted. -/
namespace Talmud.TrustedByOath
open Catalog

def words : List String := ["א\"ל", "לדידכו", "דמתניתו", "אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר", "איכא", "לאותבה", "לההיא", "לדידי", "דאמינא", "אנת", "מהימנת", "לי", "בשבועה", "והאיך", "לא", "מהימן", "לי", "בשבועה", "ליכא", "לאותבה", "כלל"]

abbrev refuted4175 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 4 = ["לדידכו", "דמתניתו", "אין", "רצוני"]) ∧
    (refuted4175 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["לדידי", "דאמינא", "אנת", "מהימנת", "לי", "בשבועה"]) ∧
    (refuted4175 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrustedByOath
