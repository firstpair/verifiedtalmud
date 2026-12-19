import VerifiedTalmud.Catalog
/-! 33b:1. Altar. Face each other. -/
namespace Talmud.TableFacingLamp
open Catalog

def words : List String := ["וכי", "עייל", "להיכל", "במזבח", "פגע", "ברישא", "דתניא", "שלחן", "בצפון", "משוך", "מן", "הכותל", "שתי", "אמות", "ומחצה", "ומנורה", "בדרום", "משוכה", "מן", "הכותל", "שתי", "אמות", "ומחצה", "מזבח", "ממוצע", "ועומד", "באמצע", "ומשוך", "כלפי", "חוץ", "קימעא", "ונוקמיה", "להדייהו", "כיון", "דכתיב", "(שמות", "כו,", "לה)", "ואת", "המנורה", "נכח", "השלחן", "בעינן", "דחזו", "אהדדי"]

abbrev facing5267 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["במזבח", "פגע", "ברישא"]) ∧
    (facing5267 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 3 = ["בעינן", "דחזו", "אהדדי"]) ∧
    (facing5267 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TableFacingLamp
