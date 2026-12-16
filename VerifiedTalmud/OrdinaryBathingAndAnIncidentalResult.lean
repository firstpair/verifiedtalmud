import VerifiedTalmud.Catalog
/-! 147a:12–13. In the mishna’s Shabbat distinction, the first field tracks permission for the manner of washing and the second records the outcome. The mishna distinguishes the specifically described action from ordinary washing even for the same outcome. The next question concerns the temperature of cave water. -/
namespace Talmud.OrdinaryBathingAndAnIncidentalResult
open Catalog

def paragraph12 : List String := ["סכין", "וממשמשין", "אבל", "לא", "מתעמלין", "ולא", "מתגררין", "אין", "יורדין", "לקורדימא", "ואין", "עושין", "אפיקטויזין", "ואין", "מעצבין", "את", "הקטן", "ואין", "מחזירין", "את", "השבר", "מי", "שנפרקה", "ידו", "ורגלו", "לא", "יטרפם", "בצונן", "אבל", "רוחץ", "הוא", "כדרכו", "ואם", "נתרפא", "נתרפא:"]
def paragraph13 : List String := ["גמ׳", "קתני", "מי", "מערה", "דומיא", "דמי", "טבריא", "מה", "מי", "טבריא", "חמין", "אף", "מי", "מערה", "חמין", "הרוחץ", "דיעבד", "אין", "לכתחילה", "לא", "מכלל"]

def words : List String := paragraph12 ++ paragraph13
abbrev permitted361 (ordinary recovered : Bool) := (ordinary, recovered)

theorem textualCase (r : Bool) :
    ((words.drop 25).take 10 = ["לא", "יטרפם", "בצונן", "אבל", "רוחץ", "הוא", "כדרכו", "ואם", "נתרפא", "נתרפא:"]) ∧
    ((permitted361 true r).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 25).take 7 = ["לא", "יטרפם", "בצונן", "אבל", "רוחץ", "הוא", "כדרכו"]) ∧
    ((permitted361 false r).1 ≠ (permitted361 true r).1) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OrdinaryBathingAndAnIncidentalResult
