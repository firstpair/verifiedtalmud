import VerifiedTalmud.Catalog
/-! 27a:9–10. Recipients are numbered (0 Yehoshua, 1 Akiva); the field and the tithe seem to go to different people, which is what the proof needs. First flag: the land was rented to him for his own use; second: Rabbi Akiva acted as the hand of the poor. The land was rented only for the tithe, or he was the poor’s agent, so the proof fails. -/
namespace Talmud.AkivaAcquiresForThePoor
open Catalog

def paragraph9 : List String := ["איבעיא", "להו", "שדה", "לאחד", "ומטלטלין", "לאחר", "מהו", "ת\"ש", "עישור", "שאני", "עתיד", "למוד", "נתון", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים", "ומקומו", "מושכר", "לו"]
def paragraph10 : List String := ["מאי", "מושכר", "מושכר", "למעשר", "ואי", "בעית", "אימא", "שאני", "ר'", "עקיבא", "דיד", "עניים", "הוה"]

def words : List String := paragraph9 ++ paragraph10
abbrev toAnother (fieldTo movablesTo : Nat) : Bool := decide (fieldTo ≠ movablesTo)
abbrev proofHolds (rentedForHimself handOfPoor : Bool) : Bool := rentedForHimself && !handOfPoor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 8 = ["נתון", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים"]) ∧
    (toAnother 0 1 = true ∧ toAnother 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 9 = ["ואי", "בעית", "אימא", "שאני", "ר'", "עקיבא", "דיד", "עניים", "הוה"]) ∧
    (proofHolds true false = true ∧ proofHolds r true = false ∧ proofHolds false h = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.AkivaAcquiresForThePoor
