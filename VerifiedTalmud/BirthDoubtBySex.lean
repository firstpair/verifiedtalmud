import VerifiedTalmud.Catalog
/-! 54b:6. A true flag marks the birth of a male. He draws his conclusion from the contrast between the two cases. -/
namespace Talmud.BirthDoubtBySex
open Catalog

def words : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "ביולדת", "זכר", "איכא", "לספוקי", "ביולדת", "נקבה", "ליכא", "לספוקי", "אלא", "לאו", "שמע", "מינה", "עולין", "שמע", "מינה"]

abbrev doubtful (male : Bool) := male

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 3).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-pappa» then decide ((words.drop 8).take 1 = ["פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 9).take 8 = ["ביולדת", "זכר", "איכא", "לספוקי", "ביולדת", "נקבה", "ליכא", "לספוקי"]) ∧
    (doubtful m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 3 = ["שמע", "מינה", "עולין"]) ∧
    (doubtful a ≠ doubtful b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BirthDoubtBySex
