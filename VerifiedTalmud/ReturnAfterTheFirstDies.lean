import VerifiedTalmud.Catalog
/-! 13a:1–2. The flag marks the death of the first High Priest. The flag marks that the first is alive. -/
namespace Talmud.ReturnAfterTheFirstDies
open Catalog

def paragraph1 : List String := ["הלכה", "כר'", "יוסי", "ומודה", "ר'", "יוסי", "שאם", "עבר", "ועבד", "עבודתו", "כשרה", "אמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר'", "יוסי", "ומודה", "ר'", "יוסי", "שאם", "מת", "ראשון", "שחוזר", "לעבודתו"]
def paragraph2 : List String := ["פשיטא", "מהו", "דתימא", "הויא", "ליה", "צרה", "מחיים", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev returns (firstDied : Bool) := firstDied
abbrev rivalWhileAlive (firstAlive : Bool) := firstAlive

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 11).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["שאם", "מת", "ראשון", "שחוזר", "לעבודתו"]) ∧
    (returns d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 6 = ["מהו", "דתימא", "הויא", "ליה", "צרה", "מחיים"]) ∧
    (d = true → rivalWhileAlive (!d) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReturnAfterTheFirstDies
