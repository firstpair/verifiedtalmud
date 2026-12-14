import VerifiedTalmud.Catalog
/-! 43b:5–6. The first flag marks a partition made for the sake of the living, the second one made for the dead alone. Two people sit beside it and spread a mat over themselves; when they leave, the shade stays. The number counts those who sit. Sheila Mari, who teaches the same baraita, has no catalog entry. -/
namespace Talmud.PartitionForTheDeadThroughTheLiving
open Catalog

def paragraph5 : List String := ["אמר", "להו", "רב", "ששת", "פוקו", "ואמרו", "ליה", "לר'", "יצחק", "כבר", "תרגמא", "רב", "הונא", "לשמעתיך", "בבבל", "דא\"ר", "הונא", "עושין", "מחיצה", "למת", "בשביל", "חי", "ואין", "עושין", "מחיצה", "למת", "בשביל", "מת"]
def paragraph6 : List String := ["מאי", "היא", "דא\"ר", "שמואל", "בר", "יהודה", "וכן", "תנא", "שילא", "מרי", "מת", "המוטל", "בחמה", "באים", "שני", "בני", "אדם", "ויושבין", "בצדו", "חם", "להם", "מלמטה", "זה", "מביא", "מטה", "ויושב", "עליה", "וזה", "מביא", "מטה", "ויושב", "עליה", "חם", "להם", "מלמעלה", "מביאים", "מחצלת", "ופורסין", "עליהן", "זה", "זוקף", "מטתו", "ונשמט", "והולך", "לו", "וזה", "זוקף", "מטתו", "ונשמט", "והולך", "לו", "ונמצאת", "מחיצה", "עשויה", "מאליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev partitionAllowed (forLiving forDead : Bool) : Bool := forLiving
abbrev viaLiving (sitters : Nat) (forLiving : Bool) : Bool := forLiving && decide (sitters ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 8).take 2 = ["יצחק", "כבר"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["רב", "הונא", "לשמעתיך"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 31).take 3 = ["שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 17).take 11 = ["עושין", "מחיצה", "למת", "בשביל", "חי", "ואין", "עושין", "מחיצה", "למת", "בשביל", "מת"]) ∧
    (partitionAllowed l d = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 41).take 6 = ["באים", "שני", "בני", "אדם", "ויושבין", "בצדו"]) ∧
    (viaLiving 2 true = true ∧ viaLiving 0 true = false ∧ viaLiving 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionForTheDeadThroughTheLiving
