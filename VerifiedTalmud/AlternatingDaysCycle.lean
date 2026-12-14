import VerifiedTalmud.Catalog
/-! 54a:2–3. Seven menstrual days come first; the eighth day, a day of no bleeding, is the first permitted day. The cycle consists of the seven menstrual days followed by the eleven days of ziva. -/
namespace Talmud.AlternatingDaysCycle
open Catalog

def paragraph2 : List String := ["דתניא", "יום", "אחד", "טמא", "ויום", "אחד", "טהור", "משמשת", "שמיני", "ולילו", "עמו"]
def paragraph3 : List String := ["וארבעה", "לילות", "מתוך", "שמונה", "עשר", "יום", "ואם", "היתה", "רואה", "מבערב", "אינה", "משמשת", "אלא", "שמיני", "בלבד"]

def words : List String := paragraph2 ++ paragraph3
abbrev niddahDays : Nat := 7
abbrev zivaDays : Nat := 11

theorem textualCase (d : Nat) :
    ((words.drop 7).take 4 = ["משמשת", "שמיני", "ולילו", "עמו"]) ∧
    (d = niddahDays + 1 → d = 8) := by
  refine ⟨by decide, ?_⟩
  unfold niddahDays
  omega

theorem consequence (c : Nat) :
    ((words.drop 11).take 6 = ["וארבעה", "לילות", "מתוך", "שמונה", "עשר", "יום"]) ∧
    (c = niddahDays + zivaDays → c = 18) := by
  refine ⟨by decide, ?_⟩
  unfold niddahDays zivaDays
  omega

end Talmud.AlternatingDaysCycle
