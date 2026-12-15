import VerifiedTalmud.Catalog
/-! 54a:18–19. The flags mark that the father is alive and that the verse “the nakedness of your father’s wife” is read for the time after his death, as Rabbi Yehuda reads it. The Rabbis derive the prohibition itself from that verse. Rabbi Yehuda (the Tanna, ben Ilai) uses it for the prohibition after the father’s death. -/
namespace Talmud.RabbiYehudaOnTheFathersWifeAfterDeath
open Catalog

def paragraph18 : List String := ["ורבנן", "אזהרה", "לאשת", "אביו", "מנא", "להו", "נפקא", "להו", "מערות", "אשת", "אביך", "לא", "תגלה"]
def paragraph19 : List String := ["ור'", "יהודה", "ההוא", "מיבעי", "ליה", "לאזהרה", "לאשת", "אביו", "לאחר", "מיתה"]

def words : List String := paragraph18 ++ paragraph19
abbrev forbidden (fatherAlive yehudaReading : Bool) : Bool := fatherAlive || yehudaReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ורבנן", "אזהרה", "לאשת", "אביו", "מנא", "להו"]) ∧
    (forbidden true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 10 = ["ור'", "יהודה", "ההוא", "מיבעי", "ליה", "לאזהרה", "לאשת", "אביו", "לאחר", "מיתה"]) ∧
    (forbidden false true = true ∧ forbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.RabbiYehudaOnTheFathersWifeAfterDeath
