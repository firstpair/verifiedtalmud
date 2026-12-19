import VerifiedTalmud.Catalog
/-! 2b:10–11. We built. Reign until Messiah. -/
namespace Talmud.NationsEnterDespiteFailure
open Catalog

def paragraph10 : List String := ["וכי", "מאחר", "דחזית", "מלכות", "פרס", "למלכות", "רומי", "דלא", "מהניא", "ולא", "מידי", "מאי", "טעמא", "עיילא", "אמרי", "אינהו", "סתרי", "בית", "המקדש", "ואנן", "בנינן", "וכן", "לכל", "אומה", "ואומה"]
def paragraph11 : List String := ["וכי", "מאחר", "דחזו", "לקמאי", "דלא", "מהני", "ולא", "מידי", "מ\"ט", "עיילי", "סברי", "הנך", "אישתעבדו", "בהו", "בישראל", "ואנן", "לא", "שעבדנו", "בישראל", "מאי", "שנא", "הני", "דחשיבי", "ומאי", "שנא", "הני", "דלא", "חשיבי", "להו", "משום", "דהנך", "משכי", "במלכותייהו", "עד", "דאתי", "משיחא"]

def words : List String := paragraph10 ++ paragraph11
abbrev enter4691 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 6 = ["אינהו", "סתרי", "בית", "המקדש", "ואנן", "בנינן"]) ∧
    (enter4691 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 7 = ["משום", "דהנך", "משכי", "במלכותייהו", "עד", "דאתי", "משיחא"]) ∧
    (enter4691 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NationsEnterDespiteFailure
