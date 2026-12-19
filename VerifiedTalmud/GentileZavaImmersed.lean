import VerifiedTalmud.Catalog
/-! 43b:1–2. Asked. Unresolved. -/
namespace Talmud.GentileZavaImmersed
open Catalog

def paragraph1 : List String := ["וירדה", "וטבלה", "מהו"]
def paragraph2 : List String := ["אם", "תמצי", "לומר", "בתר", "עקירה", "אזלינן", "אע\"ג", "דמצי", "נקיט", "להו", "ה\"מ", "ישראלית", "דטמאה", "דאורייתא", "אבל", "עובדת", "כוכבים", "זבה", "דטמאה", "דרבנן", "לא", "או", "דילמא", "לא", "שנא", "תיקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved5371 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["וירדה", "וטבלה", "מהו"]) ∧
    (resolved5371 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["או", "דילמא", "לא", "שנא", "תיקו"]) ∧
    (resolved5371 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileZavaImmersed
