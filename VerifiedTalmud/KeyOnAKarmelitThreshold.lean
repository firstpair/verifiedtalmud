import VerifiedTalmud.Catalog
/-! 101b:7–8. The flag says whether the lock is four handbreadths. Carrying from karmelit to private domain. -/
namespace Talmud.KeyOnAKarmelitThreshold
open Catalog

def paragraph7 : List String := ["מדקאמר", "וכן", "חנויות", "מכלל", "דבאיסקופת", "כרמלית", "עסקינן", "האי", "מנעול", "היכי", "דמי", "אי", "דלית", "ביה", "ארבעה", "מקום", "פטור", "הוא"]
def paragraph8 : List String := ["ואי", "אית", "ביה", "ארבעה", "בהא", "לימא", "רבנן", "אף", "בזמן", "שהמנעול", "למעלה", "מי'", "מביא", "מפתח", "מע\"ש", "ומניחו", "באיסקופה", "למחר", "פותח", "ונועל", "בו", "ומחזירו", "לאיסקופה", "או", "לחלון", "שעל", "גבי", "הפתח", "והא", "קא", "מטלטל", "מכרמלית", "לרה\"י"]

def words : List String := paragraph7 ++ paragraph8
abbrev transfer3284 (lockFour : Bool) : Bool := !lockFour

theorem textualCase  :
    ((words.drop 7).take 11 = ["האי", "מנעול", "היכי", "דמי", "אי", "דלית", "ביה", "ארבעה", "מקום", "פטור", "הוא"]) ∧
    (transfer3284 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 5 = ["והא", "קא", "מטלטל", "מכרמלית", "לרה\"י"]) ∧
    (transfer3284 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeyOnAKarmelitThreshold
