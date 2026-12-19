import VerifiedTalmud.Catalog
/-! 16b:5. First night. Delicate. -/
namespace Talmud.DelicateBathesInMourning
open Catalog

def words : List String := ["מתני׳", "רחץ", "לילה", "הראשון", "שמתה", "אשתו", "אמרו", "לו", "תלמידיו", "למדתנו", "רבינו", "שאבל", "אסור", "לרחוץ", "אמר", "להם", "איני", "כשאר", "בני", "אדם", "אסטניס", "אני"]

abbrev bathes4611 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["רחץ", "לילה", "הראשון", "שמתה", "אשתו"]) ∧
    (bathes4611 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["איני", "כשאר", "בני", "אדם", "אסטניס", "אני"]) ∧
    (bathes4611 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DelicateBathesInMourning
