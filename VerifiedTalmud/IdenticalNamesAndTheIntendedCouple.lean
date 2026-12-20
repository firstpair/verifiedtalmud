import VerifiedTalmud.Catalog
/-! 24a:16, 24a:17. Use a couple identifier independent of names. In the marketplace example the text has no intended couple. Under the stated designation requirement it cannot serve any couple. Here a real couple was intended. Even with matching names the required designation holds just for the same identifier. The following example sharpens the distinction to identically named wives. -/
namespace Talmud.IdenticalNamesAndTheIntendedCouple
open Catalog

def paragraph16 : List String := ["מתני׳", "כל", "גט", "שנכתב", "שלא", "לשום", "אשה", "פסול", "כיצד", "היה", "עובר", "בשוק", "ושמע", "קול", "סופרים", "מקרין", "איש", "פלוני", "מגרש", "את", "פלונית", "ממקום", "פלוני", "ואמר", "זה", "שמי", "וזה", "שם", "אשתי", "פסול", "לגרש", "בו"]
def paragraph17 : List String := ["יתר", "מיכן", "כתב", "לגרש", "את", "אשתו", "ונמלך", "מצאו", "בן", "עירו", "ואמר", "לו", "שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך", "פסול", "לגרש", "בו"]
def context24bp1 : List String := ["יתר", "מיכן", "היו", "לו", "שתי", "נשים", "ושמותיהן", "שוות", "כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה"]
def words : List String := paragraph16 ++ paragraph17

def designated (namesAgree : Bool) (writtenFor : Option Nat) (actual : Nat) :=
  namesAgree = true ∧ writtenFor = some actual

theorem practice (target : Nat) :
    ((words.drop 1).take 7 = ["כל", "גט", "שנכתב", "שלא", "לשום", "אשה", "פסול"] ∧
     (words.drop 24).take 5 = ["זה", "שמי", "וזה", "שם", "אשתי"]) ∧
    (¬designated true none target ∧ designated true (some target) target) := by
  refine ⟨by decide, ?_⟩
  simp [designated]

theorem changedMind (originalCouple second : Nat) :
    ((context24bp1.drop 4).take 4 = ["שתי", "נשים", "ושמותיהן", "שוות"] ∧
     (words.drop 34).take 5 = ["כתב", "לגרש", "את", "אשתו", "ונמלך"] ∧
     (words.drop 44).take 6 = ["שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך"] ∧
     (words.drop 50).take 3 = ["פסול", "לגרש", "בו"]) ∧
    (designated true (some originalCouple) second ↔ originalCouple = second) := by
  refine ⟨by decide, ?_⟩
  simp [designated]

end Talmud.IdenticalNamesAndTheIntendedCouple
