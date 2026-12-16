import VerifiedTalmud.Catalog
/-! 4b:1–3. Model the objection as a challenge to a claim of higher knowledge alongside ignorance of the animal. This records the tension raised by the speaker. The restriction to carrying burdens gives way to a claim of occasional riding. Both replies end with the same limiting word. -/
namespace Talmud.TheClaimToKnowAndTheDonkeysAnswer
open Catalog

def paragraph1 : List String := ["(במדבר", "כד,", "טז)", "ויודע", "דעת", "עליון", "אפשר", "דעת", "בהמתו", "לא", "הוה", "ידע", "דעת", "עליון", "מי", "הוה", "ידע"]
def paragraph2 : List String := ["מאי", "דעת", "בהמתו", "לא", "הוה", "ידע", "בעידנא", "דחזו", "ליה", "דהוה", "רכיב", "אחמריה", "אמרו", "ליה", "מאי", "טעמא", "לא", "רכבתא", "אסוסיא", "אמר", "להו", "ברטיבא", "שדאי", "ליה", "מיד", "ותאמר", "האתון", "הלא", "אנכי", "אתונך", "אמר", "לה", "לטעינא", "בעלמא"]
def paragraph3 : List String := ["אמרה", "ליה", "אשר", "רכבת", "עלי", "אמר", "לה", "אקראי", "בעלמא", "אמרה", "ליה", "מעודך", "ועד", "היום", "הזה", "ולא", "עוד", "אלא", "שאני", "עושה", "לך", "רכיבות", "ביום", "ואישות", "בלילה", "כתיב", "הכא", "ההסכן", "הסכנתי", "וכתיב", "התם", "(מלכים", "א", "א,", "ב)", "ותהי", "לו", "סוכנת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev challenge150 (higher animal : Bool) := higher && !animal

theorem textualCase (h a : Bool) :
    ((words.drop 3).take 3 = ["ויודע", "דעת", "עליון"] ∧
     (words.drop 7).take 5 = ["דעת", "בהמתו", "לא", "הוה", "ידע"] ∧
     (words.drop 12).take 5 = ["דעת", "עליון", "מי", "הוה", "ידע"]) ∧
    (challenge150 h a = true ↔ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence  :
    ((words.drop 49).take 2 = ["לטעינא", "בעלמא"] ∧
     (words.drop 53).take 3 = ["אשר", "רכבת", "עלי"] ∧
     (words.drop 58).take 2 = ["אקראי", "בעלמא"] ∧
     (words.drop 62).take 4 = ["מעודך", "ועד", "היום", "הזה"]) ∧
    (paragraph2.getLast? = some "בעלמא" ∧ (paragraph3.drop 7).take 2 = ["אקראי","בעלמא"] ∧ (paragraph3.drop 11).take 4 = ["מעודך","ועד","היום","הזה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheClaimToKnowAndTheDonkeysAnswer
