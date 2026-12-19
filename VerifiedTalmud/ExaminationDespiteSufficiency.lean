import VerifiedTalmud.Catalog
/-! 11a:7. The flag says whether exempt. Niddah and pure-blood days. -/
namespace Talmud.ExaminationDespiteSufficiency
open Catalog

def words : List String := ["מתני׳", "אע\"פ", "שאמרו", "דיה", "שעתה", "צריכה", "להיות", "בודקת", "חוץ", "מן", "הנדה", "והיושבת", "על", "דם", "טוהר"]

abbrev examine3864 (exempt : Bool) : Bool := !exempt

theorem textualCase  :
    ((words.drop 5).take 3 = ["צריכה", "להיות", "בודקת"]) ∧
    (examine3864 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["חוץ", "מן", "הנדה", "והיושבת", "על", "דם", "טוהר"]) ∧
    (examine3864 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminationDespiteSufficiency
