import VerifiedTalmud.Catalog
/-! 99b:7. The flags mark food of the same kind and an exudate that is mere sweat. A food mixed with its own kind is not nullified. Brine is merely the fish’s sweat, so it does not count as the fish itself. -/
namespace Talmud.BrineIsMereSweat
open Catalog

def words : List String := ["והאמר", "רבי", "יהודה", "מין", "במינו", "לא", "בטיל", "שאני", "ציר", "דזיעה", "בעלמא", "הוא:"]

abbrev nullified (sameKind mereSweat : Bool) : Bool := !sameKind || mereSweat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["מין", "במינו", "לא", "בטיל"]) ∧
    (nullified true false = false ∧ nullified false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["שאני", "ציר", "דזיעה", "בעלמא"]) ∧
    (nullified k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BrineIsMereSweat
