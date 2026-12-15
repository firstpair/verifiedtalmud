import VerifiedTalmud.Catalog
/-! 60b:9–11. The flag says he vowed for “today”, the number the hours left in the day. “Today” lasts until dark; “one day” in the mishna’s latter clause runs a full day from time to time. The flags say he vowed for “this year” and that the year was made a leap year. He is forbidden for the year and its added month, thirteen months instead of twelve. -/
namespace Talmud.TodayOneDayAndALeapYear
open Catalog

def paragraph9 : List String := ["ת\"ש", "ממתניתין", "קונם", "יין", "שאני", "טועם", "היום", "אין", "אסור", "אלא", "עד", "שתחשך", "הא", "יום", "כיום", "אחד", "דמי"]
def paragraph10 : List String := ["אימא", "סיפא", "אמר", "יום", "אחד", "אסור", "מיום", "ליום", "הא", "יום", "כהיום", "דמי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
def paragraph11 : List String := ["אמר", "רב", "אשי", "ת\"ש", "קונם", "יין", "שאני", "טועם", "השנה", "נתעברה", "השנה", "אסור", "בה", "ובעיבורה", "היכי", "דמי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forbiddenHours (saidToday : Bool) (hoursLeft : Nat) : Nat := if saidToday then hoursLeft else 24
abbrev monthsForbidden (saidThisYear leap : Bool) : Nat := if saidThisYear && leap then 13 else 12

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 34).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["אין", "אסור", "אלא", "עד", "שתחשך"]) ∧
    (forbiddenHours true h = h ∧ forbiddenHours false h = 24) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 43).take 5 = ["נתעברה", "השנה", "אסור", "בה", "ובעיבורה"]) ∧
    (monthsForbidden true true = 13 ∧ monthsForbidden true false = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TodayOneDayAndALeapYear
