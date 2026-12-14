import VerifiedTalmud.Catalog
/-! 19a:3–4. A true flag means it still needs sunset after immersion. The flags record that he holds the vessel and that he runs at twilight. -/
namespace Talmud.IntentShownByRunning
open Catalog

def paragraph3 : List String := ["רבי", "שמעון", "שזורי", "אומר", "אף", "בחול", "אין", "מטבילין", "אותו", "מפני", "שצריך", "הערב", "שמש"]
def paragraph4 : List String := ["ותנא", "קמא", "לא", "בעי", "הערב", "שמש", "אמר", "רבא", "אשכחתינהו", "לרבנן", "דבי", "רב", "דיתבי", "וקא", "אמרי", "במחשבתו", "נכרת", "מתוך", "מעשיו", "קמפלגי", "והיכי", "דמי", "כגון", "דנקיט", "מנא", "בידיה", "ורהיט", "ואזיל", "בין", "השמשות", "לאטבוליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev immerseNow (needsSunset : Bool) := !needsSunset
abbrev evident (holdsVessel runs : Bool) := holdsVessel && runs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 1).take 2 = ["שמעון", "שזורי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["אף", "בחול", "אין", "מטבילין", "אותו", "מפני", "שצריך", "הערב", "שמש"]) ∧
    (immerseNow n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 9 = ["כגון", "דנקיט", "מנא", "בידיה", "ורהיט", "ואזיל", "בין", "השמשות", "לאטבוליה"]) ∧
    (evident h r = true ↔ h = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.IntentShownByRunning
