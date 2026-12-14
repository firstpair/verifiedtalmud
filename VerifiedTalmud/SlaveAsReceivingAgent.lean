import VerifiedTalmud.Catalog
/-! 23b:6–7. The first flag marks a bill of divorce, the second a document handed over by the slave’s own master. This is the first of the two statements Rav Shmuel bar Yehuda reports from Rabbi Yoḥanan. -/
namespace Talmud.SlaveAsReceivingAgent
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אין", "העבד", "נעשה", "שליח", "לקבל", "גט", "אשה", "מיד", "בעלה", "לפי", "שאינו", "בתורת", "גיטין", "וקידושין", "ואע\"פ", "ששנינו", "הרי", "את", "שפחה", "וולדך", "בן", "חורין", "אם", "היתה", "עוברה", "זכתה", "לו"]
def paragraph7 : List String := ["מאי", "אם", "היתה", "עוברה", "זכתה", "לו", "כי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר", "ר'", "יוחנן", "תרתי", "אמר", "נראים", "דברים", "שהעבד", "מקבל", "גט", "לחבירו", "מיד", "רבו", "של", "חבירו", "אבל", "לא", "מיד", "רבו", "שלו"]

def words : List String := paragraph6 ++ paragraph7
abbrev canReceive (forWife ownMaster : Bool) := !forWife && !ownMaster

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 43).take 3 = ["שמואל", "בר", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 9 = ["אין", "העבד", "נעשה", "שליח", "לקבל", "גט", "אשה", "מיד", "בעלה"]) ∧
    (canReceive true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 13 = ["שהעבד", "מקבל", "גט", "לחבירו", "מיד", "רבו", "של", "חבירו", "אבל", "לא", "מיד", "רבו", "שלו"]) ∧
    (canReceive false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SlaveAsReceivingAgent
