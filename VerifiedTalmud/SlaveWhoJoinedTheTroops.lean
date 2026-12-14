import VerifiedTalmud.Catalog
/-! 44a:9–10. The first flag marks that the master can recover the slave in Jewish courts, the second in gentile courts. The dilemma concerns a slave who joined the troops and cannot be recovered in either. The first flag marks that the owner sold the house to a gentile, the second that a gentile seized it beyond recovery. The money of a house sold to a gentile is forbidden, but when a gentile seized it and it cannot be recovered in any court, the owner may take its price. -/
namespace Talmud.SlaveWhoJoinedTheTroops
open Catalog

def paragraph9 : List String := ["בעו", "מיניה", "מרבי", "אמי", "עבד", "שהפיל", "עצמו", "לגייסות", "ואין", "רבו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מהו", "שיטול", "את", "דמיו"]
def paragraph10 : List String := ["א\"ל", "ר'", "ירמיה", "לרבי", "זריקא", "פוק", "עיין", "במכילתיך", "נפק", "דק", "ואשכח", "דתניא", "המוכר", "ביתו", "לעובד", "כוכבים", "דמיו", "אסורין", "ועובד", "כוכבים", "שאנס", "ביתו", "של", "ישראל", "ואין", "בעליו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מותר", "ליטול", "את", "דמיו", "וכותב", "ומעלה", "בערכאות", "שלהן", "מפני", "שהוא", "כמציל", "מידם"]

def words : List String := paragraph9 ++ paragraph10
abbrev unrecoverable (israelCourts gentileCourts : Bool) := !israelCourts && !gentileCourts
abbrev mayTakePrice (sold unrecoverableSeizure : Bool) := !sold && unrecoverableSeizure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["מרבי", "אמי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 25).take 1 = ["ירמיה"]) else
  if p = «rabbi-zerika» then decide ((words.drop 26).take 2 = ["לרבי", "זריקא"]) else
  false

theorem textualCase (g i : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 8).take 11 = ["ואין", "רבו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים"]) ∧
    (unrecoverable false false = true ∧ unrecoverable true g = false ∧ unrecoverable i true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

theorem consequence (u s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 41).take 6 = ["ועובד", "כוכבים", "שאנס", "ביתו", "של", "ישראל"]) ∧
    (mayTakePrice false true = true ∧ mayTakePrice true u = false ∧ mayTakePrice s false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

end Talmud.SlaveWhoJoinedTheTroops
