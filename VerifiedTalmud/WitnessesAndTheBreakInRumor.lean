import VerifiedTalmud.Catalog
/-! 24b:11. Rav Sheshet challenges Rav in 24b:9–10. On the proposed reading of the baraita, witnesses require dismissal even after an intervening marriage. Compare the inference in Rav Sheshet’s objection with a dismissal rule requiring witnesses. This isolates the objection before the reply. -/
namespace Talmud.WitnessesAndTheBreakInRumor
open Catalog

def words : List String := ["ה\"ד", "אי", "דאיכא", "עדים", "כי", "אתא", "אחר", "ואפסקיה", "לקלא", "מאי", "הוי", "אלא", "לאו", "דליכא", "עדים", "וטעמא", "דאתא", "אחר", "ואפסקיה", "לקלא", "הא", "לאו", "הכי", "מפקינן"]

def context24bp9 : List String := ["הנטען", "על", "אשת", "איש", "וכו':", "אמר", "רב", "ובעדים"]
def context24bp10 : List String := ["אמר", "רב", "ששת", "אמינא", "כי", "ניים", "ושכיב", "רב", "אמר", "להאי", "שמעתתא", "דתניא", "הנטען", "על", "אשת", "איש", "והוציאוה", "על", "ידו", "ונתגרשה", "מתחת", "ידי", "אחר", "אם", "כנס", "לא", "יוציא"]
abbrev remove1752 (witnesses intervening : Bool) := witnesses || !intervening
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context24bp9.drop 6).take 1 = ["רב"]) else
  if p = «rav-sheshet» then decide ((context24bp10.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 3 = ["אי", "דאיכא", "עדים"] ∧
     (words.drop 4).take 7 = ["כי", "אתא", "אחר", "ואפסקיה", "לקלא", "מאי", "הוי"]) ∧
    (remove1752 w false ≠ remove1752 w true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 4 = ["אלא", "לאו", "דליכא", "עדים"] ∧
     (words.drop 20).take 4 = ["הא", "לאו", "הכי", "מפקינן"]) ∧
    (remove1752 w i ≠ w ↔ w = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.WitnessesAndTheBreakInRumor
