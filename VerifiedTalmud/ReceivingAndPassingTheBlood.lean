import VerifiedTalmud.Catalog
/-! 64b:14–16. The first flag says the act is done by a priest, the second that the act is the receiving of the blood or later. Slaughter by a non-priest is valid; from the receiving on, priests are required. The first flag says the full bowl is taken first, the second that Reish Lakish’s rule is followed. The mishna supports Reish Lakish that one does not pass over a mitzva; taking the full bowl first is always acceptable. -/
namespace Talmud.ReceivingAndPassingTheBlood
open Catalog

def paragraph14 : List String := ["שחט", "ישראל", "וקבל", "הכהן", "וכו':", "לא", "סגיא", "דלאו", "ישראל", "היא", "גופא", "קמ\"ל", "דשחיטה", "בזר", "כשירה", "וקבל", "הכהן", "הא", "קמשמע", "לן", "מקבלה", "ואילך", "מצות", "כהונה"]
def paragraph15 : List String := ["נותנו", "לחבירו", "שמעת", "מינה", "הולכה", "שלא", "ברגל", "הויא", "הולכה", "דילמא", "הוא", "נייד", "פורתא", "ואלא", "מאי", "קמ\"ל", "הא", "קמשמע", "לן", "(משלי", "יד,", "כח)", "ברב", "עם", "הדרת", "מלך:"]
def paragraph16 : List String := ["קבל", "את", "המלא", "ומחזיר", "את", "הריקן", "וכו':", "אבל", "איפכא", "לא", "מסייע", "ליה", "לר\"ש", "בן", "לקיש", "דאמר", "ר\"ש", "בן", "לקיש", "אין", "מעבירין", "על", "המצות:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev validService (byPriest atReceiving : Bool) : Bool := byPriest || !atReceiving
abbrev acceptableOrder (fullFirst rlRule : Bool) : Bool := fullFirst || !rlRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 66).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 4 = ["מקבלה", "ואילך", "מצות", "כהונה"]) ∧
    (validService false false = true ∧ validService false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 69).take 4 = ["אין", "מעבירין", "על", "המצות:"]) ∧
    (acceptableOrder true r = true ∧ acceptableOrder false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReceivingAndPassingTheBlood
