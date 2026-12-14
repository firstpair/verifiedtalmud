import VerifiedTalmud.Catalog
/-! 25a:2. He keeps his hand on them until he finishes; the Gemara asks how he could wait so long. Until the first stream is finished; then he must take them off. Counting streams finished, the hand stays only before the first one ends. -/
namespace Talmud.HandOnTefillinTillTheFirstStream
open Catalog

def words : List String := ["וא\"ר", "הונא", "שכח", "ונכנס", "בתפילין", "לבית", "הכסא", "מניח", "ידו", "עליהן", "עד", "שיגמור", "עד", "שיגמור", "ס\"ד", "אלא", "כדאמר", "ר\"נ", "בר", "יצחק", "עד", "שיגמור", "עמוד", "ראשון", "ולפסוק", "לאלתר", "וליקום", "משום", "דרשב\"ג", "דתניא", "רשב\"ג", "אומר", "עמוד", "החוזר", "מביא", "את", "האדם", "לידי", "הדרוקן", "סילון", "החוזר", "מביא", "את", "האדם", "לידי", "ירקון:"]

abbrev keepsHand (forgot : Bool) (streamsDone : Nat) : Bool := forgot && streamsDone < 1

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["וא\"ר", "הונא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 2).take 10 = ["שכח", "ונכנס", "בתפילין", "לבית", "הכסא", "מניח", "ידו", "עליהן", "עד", "שיגמור"]) ∧
    (keepsHand true 0 = true ∧ keepsHand false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 4 = ["עד", "שיגמור", "עמוד", "ראשון"]) ∧
    (keepsHand true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandOnTefillinTillTheFirstStream
