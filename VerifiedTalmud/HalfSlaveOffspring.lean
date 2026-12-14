import VerifiedTalmud.Catalog
/-! 45b:1. Count the person as two halves, as the wording does. A true flag denotes a father who is half slave and half free, with an Israelite mother. -/
namespace Talmud.HalfSlaveOffspring
open Catalog

def words : List String := ["מנו", "רב", "יהודה", "והא", "אמר", "רב", "יהודה", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "הבא", "על", "בת", "ישראל", "אותו", "ולד", "אין", "לו", "תקנה"]

abbrev remedy (halfSlave : Bool) := !halfSlave

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (s f : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 6 = ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין"]) ∧
    (s + f = 2 → s = 1 → f = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 5 = ["אותו", "ולד", "אין", "לו", "תקנה"]) ∧
    (remedy h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalfSlaveOffspring
