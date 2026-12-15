import VerifiedTalmud.Catalog
/-! 64b:13–14. The flags mark that the thief admitted, that witnesses came afterwards, and the view that later witnesses still obligate. One who admits to a fine is exempt; one convicted by witnesses pays double. Those who read both verses of the bailee hold that one who admitted to a fine and then witnesses came is liable to double payment. -/
namespace Talmud.AdmittingAFineThenWitnesses
open Catalog

def paragraph13 : List String := ["ולמ\"ד", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "דאייתי", "ליה", "מהמצא", "תמצא", "למרשיע", "את", "עצמו", "האי", "אשר", "ירשיעון", "מאי", "דריש", "ביה", "אמר", "לך", "ההוא", "מיבעי", "ליה", "למודה", "בקנס", "דפטור"]
def paragraph14 : List String := ["ומ\"ד", "תרוייהו", "בטוען", "טענת", "גנב", "קסבר", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "חייב"]

def words : List String := paragraph13 ++ paragraph14
abbrev pays (admitted witnessesAfter laterView : Bool) : Bool := !admitted || (witnessesAfter && laterView)

theorem textualCase (w v : Bool) :
    ((words.drop 25).take 3 = ["למודה", "בקנס", "דפטור"]) ∧
    (pays true w false = false ∧ pays false w v = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 37).take 3 = ["באו", "עדים", "חייב"]) ∧
    (pays true true true = true ∧ pays true false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AdmittingAFineThenWitnesses
