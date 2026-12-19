import VerifiedTalmud.Catalog
/-! 20a:4. Oath. If oath. -/
namespace Talmud.OathProhibition
open Catalog

def words : List String := ["ת\"ר", "מבטא", "שבועה", "איסר", "שבועה", "איסור", "איסר", "אם", "אתה", "אומר", "איסר", "שבועה", "חייב", "ואם", "לאו", "פטור", "אם", "אתה", "אומר", "איסר", "שבועה", "והא", "אמרת", "איסר", "שבועה", "הוא"]

abbrev oath5542 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["מבטא", "שבועה", "איסר", "שבועה"]) ∧
    (oath5542 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אם", "אתה", "אומר", "איסר", "שבועה", "חייב"]) ∧
    (oath5542 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathProhibition
