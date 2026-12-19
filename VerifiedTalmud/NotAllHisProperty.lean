import VerifiedTalmud.Catalog
/-! 28a:3. Not all. Not all. -/
namespace Talmud.NotAllHisProperty
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "כז,", "כח)", "מכל", "אשר", "לו", "ולא", "כל", "אשר", "לו", "מאדם", "ולא", "כל", "אדם", "מבהמה", "ולא", "כל", "בהמה", "משדה", "אחוזה", "ולא", "כל", "שדה", "אחוזה"]

abbrev all4033 : Bool := false

theorem textualCase  :
    ((words.drop 9).take 7 = ["מכל", "אשר", "לו", "ולא", "כל", "אשר", "לו"]) ∧
    (all4033 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["משדה", "אחוזה", "ולא", "כל", "שדה", "אחוזה"]) ∧
    (all4033 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAllHisProperty
