import VerifiedTalmud.Catalog
/-! 69a:5–8. After an announced absence compare elapsed time with the two total durations including drying. Leave their sizes unspecified. Represent continuing presumed supervision in the wagon and shop examples by absence of the announcement. -/
namespace Talmud.AbsenceAndTheTwoBarrelThresholds
open Catalog

def paragraph5 : List String := ["מתני׳", "עובד", "כוכבים", "שהיה", "מעביר", "עם", "ישראל", "כדי", "יין", "ממקום", "למקום", "אם", "היה", "בחזקת", "המשתמר", "מותר", "אם", "הודיעו", "שהוא", "מפליג", "כדי", "שישתום", "ויסתום", "ויגוב", "רשב\"ג", "אומר", "כדי", "שיפתח", "את", "החבית", "ויגוף", "ותיגוב:"]
def paragraph6 : List String := ["המניח", "יינו", "בקרון", "או", "בספינה", "והלך", "לו", "בקפנדריא", "נכנס", "למדינה", "ורחץ", "מותר"]
def paragraph7 : List String := ["אם", "הודיעו", "שהוא", "מפליג", "כדי", "שישתום", "ויסתום", "ויגוב", "רשב\"ג", "אומר", "כדי", "שיפתח", "את", "החבית", "ויגוף", "ותיגוב:"]
def paragraph8 : List String := ["המניח", "עובד", "כוכבים", "בחנות", "אע\"פ", "שיצא", "ונכנס", "מותר", "ואם", "הודיעו", "שהוא", "מפליג", "כדי", "שישתום", "ויסתום", "ויגוב", "רשב\"ג", "אומר", "כדי", "שיפתח", "את", "החבית", "ויגוף", "ותיגוב:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev barred (announced : Bool) (elapsed threshold : Nat) := announced = true ∧ threshold ≤ elapsed

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (t hole stopper : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 5 = ["אם", "היה", "בחזקת", "המשתמר", "מותר"] ∧
     (words.drop 16).take 8 = ["אם", "הודיעו", "שהוא", "מפליג", "כדי", "שישתום", "ויסתום", "ויגוב"] ∧
     (words.drop 24).take 8 = ["רשב\"ג", "אומר", "כדי", "שיפתח", "את", "החבית", "ויגוף", "ותיגוב:"]) ∧
    ((barred true t hole ∧ ¬ barred true t stopper) ↔ hole ≤ t ∧ t < stopper) := by
  refine ⟨by decide, ?_⟩
  simp [barred]

theorem consequence (t hole stopper : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 5 = ["המניח", "יינו", "בקרון", "או", "בספינה"] ∧
     (words.drop 60).take 8 = ["המניח", "עובד", "כוכבים", "בחנות", "אע\"פ", "שיצא", "ונכנס", "מותר"]) ∧
    (¬ barred false t hole ∧ ¬ barred false t stopper) := by
  refine ⟨by decide, ?_⟩
  simp [barred]

end Talmud.AbsenceAndTheTwoBarrelThresholds
