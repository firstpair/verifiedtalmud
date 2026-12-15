import VerifiedTalmud.Catalog
/-! 31b:1–3. The first flag marks reading the twenty-four hours back from the check, the second a mishna that says “until”. On the reading from the check, “from time to time” fits the mishna as it stands. The flags are as before. Counting from the setting aside, the mishna should have said “from time until time”; since it does not, the wording fits that reading only if “until” were written, and the difficulty stands. -/
namespace Talmud.FromTimeToTimeOfCheckingOrSettingAside
open Catalog

def paragraph1 : List String := ["מעת", "לעת", "של", "הנחה"]
def paragraph2 : List String := ["תנן", "אם", "אבדו", "הרי", "זה", "חושש", "מעת", "לעת", "בשלמא", "למ\"ד", "מעת", "לעת", "של", "בדיקה", "שפיר"]
def paragraph3 : List String := ["אלא", "למ\"ד", "מעת", "לעת", "של", "הנחה", "האי", "מעת", "לעת", "עד", "מעת", "לעת", "מיבעי", "ליה", "קשיא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fitsWording (fromChecking saysUntil : Bool) : Bool := fromChecking || saysUntil

theorem textualCase (u : Bool) :
    ((words.drop 14).take 5 = ["מעת", "לעת", "של", "בדיקה", "שפיר"]) ∧
    (fitsWording true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 25).take 8 = ["האי", "מעת", "לעת", "עד", "מעת", "לעת", "מיבעי", "ליה"]) ∧
    (fitsWording false u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FromTimeToTimeOfCheckingOrSettingAside
