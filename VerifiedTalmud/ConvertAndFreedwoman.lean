import VerifiedTalmud.Catalog
/-! 13a:22–23. The flag marks having been included in the curse. Rabbi Elazar son of Rabbi Tzadok has namesakes in the catalog and is not modeled. The flags mark eating what a mouse has eaten from and eating the mouse. -/
namespace Talmud.ConvertAndFreedwoman
open Catalog

def paragraph22 : List String := ["שאלו", "תלמידיו", "את", "רבי", "אלעזר", "ברבי", "צדוק", "מפני", "מה", "הכל", "רצין", "לישא", "גיורת", "ואין", "הכל", "רצין", "לישא", "משוחררת", "אמר", "להם", "זו", "היתה", "בכלל", "ארור", "וזו", "לא", "היתה", "בכלל", "ארור", "דבר", "אחר", "זו", "היתה", "בחזקת", "שמור", "וזו", "לא", "היתה", "בחזקת", "שמור"]
def paragraph23 : List String := ["שאלו", "תלמידיו", "את", "רבי", "אלעזר", "מפני", "מה", "הכלב", "מכיר", "את", "קונו", "וחתול", "אינו", "מכיר", "את", "קונו", "אמר", "להם", "ומה", "האוכל", "ממה", "שעכבר", "אוכל", "משכח", "האוכל", "עכבר", "עצמו", "עאכ\"ו"]

def words : List String := paragraph22 ++ paragraph23
abbrev preferred (underCurse : Bool) := !underCurse
abbrev forgets (leavings mouse : Bool) := leavings || mouse

theorem textualCase (c : Bool) :
    ((words.drop 20).take 9 = ["זו", "היתה", "בכלל", "ארור", "וזו", "לא", "היתה", "בכלל", "ארור"]) ∧
    (preferred c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 58).take 9 = ["ומה", "האוכל", "ממה", "שעכבר", "אוכל", "משכח", "האוכל", "עכבר", "עצמו"]) ∧
    (forgets false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConvertAndFreedwoman
