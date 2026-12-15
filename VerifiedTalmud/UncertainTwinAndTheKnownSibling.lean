import VerifiedTalmud.Catalog
/-! 28a:12–16. Track the paired legal schedules in the Mishnah when the other twin remains unclassified. Treat the rejected inference from Yitzhak’s teaching as a historical premise of the argument only. Compare legal possibilities. -/
namespace Talmud.UncertainTwinAndTheKnownSibling
open Catalog

def paragraph12 : List String := ["מתני׳", "המפלת", "טומטום", "ואנדרוגינוס", "תשב", "לזכר", "ולנקבה"]
def paragraph13 : List String := ["טומטום", "וזכר", "אנדרוגינוס", "וזכר", "תשב", "לזכר", "ולנקבה", "טומטום", "ונקבה", "אנדרוגינוס", "ונקבה", "תשב", "לנקבה", "בלבד"]
def paragraph14 : List String := ["יצא", "מחותך", "או", "מסורס", "משיצא", "רובו", "הרי", "הוא", "כילוד", "יצא", "כדרכו", "עד", "שיצא", "רוב", "ראשו", "ואיזהו", "רוב", "ראשו", "משיצא", "פדחתו"]
def paragraph15 : List String := ["גמ׳", "השתא", "טומטום", "לחודיה", "ואנדרוגינוס", "לחודיה", "אמר", "תשב", "לזכר", "ולנקבה", "טומטום", "וזכר", "אנדרוגינוס", "וזכר", "מיבעיא"]
def paragraph16 : List String := ["איצטריך", "מהו", "דתימ'", "הואיל", "וא\"ר", "יצחק", "אשה", "מזרעת", "תחל'", "יולדת", "זכר", "איש", "מזריע", "תחלה", "יולדת", "נקבה", "אימא", "מדהאי", "זכר", "האי", "נמי", "זכר", "קמ\"ל", "אימא", "שניהם", "הזריעו", "בבת", "אחת", "זו", "זכר", "וזה", "נקבה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev dualSchedule (knownFemale possibleFemale possibleMale : Bool) := !knownFemale && possibleFemale && possibleMale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 61).take 1 = ["יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 7 = ["טומטום", "וזכר", "אנדרוגינוס", "וזכר", "תשב", "לזכר", "ולנקבה"] ∧
     (words.drop 14).take 7 = ["טומטום", "ונקבה", "אנדרוגינוס", "ונקבה", "תשב", "לנקבה", "בלבד"]) ∧
    (dualSchedule f true true = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 72).take 7 = ["אימא", "מדהאי", "זכר", "האי", "נמי", "זכר", "קמ\"ל"] ∧
     (words.drop 84).take 4 = ["זו", "זכר", "וזה", "נקבה"]) ∧
    (dualSchedule false m true ≠ dualSchedule false false true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.UncertainTwinAndTheKnownSibling
