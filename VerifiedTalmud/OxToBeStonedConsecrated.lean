import VerifiedTalmud.Catalog
/-! 44b:21. The flag says whether judged; not consecrated. Consecrated. -/
namespace Talmud.OxToBeStonedConsecrated
open Catalog

def words : List String := ["מתני׳", "שור", "שהוא", "יוצא", "ליסקל", "והקדישו", "בעליו", "אינו", "מוקדש", "שחטו", "בשרו", "אסור", "ואם", "עד", "שלא", "נגמר", "דינו", "הקדישו", "בעליו", "מוקדש", "ואם", "שחטו", "בשרו", "מותר"]

abbrev consecrated5341 (judged : Bool) : Bool := !judged

theorem textualCase  :
    ((words.drop 1).take 8 = ["שור", "שהוא", "יוצא", "ליסקל", "והקדישו", "בעליו", "אינו", "מוקדש"]) ∧
    (consecrated5341 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["ואם", "עד", "שלא", "נגמר", "דינו", "הקדישו", "בעליו", "מוקדש"]) ∧
    (consecrated5341 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxToBeStonedConsecrated
