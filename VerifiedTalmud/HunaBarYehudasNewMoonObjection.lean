import VerifiedTalmud.Catalog
/-! 47b:13. The evidence itself follows the page turn. Assume the ordered heights on Shevuot 48a:1, accepting two versus three but rejecting three versus five. Fit a uniform difference threshold only to these examples. -/
namespace Talmud.HunaBarYehudasNewMoonObjection
open Catalog

def words : List String := ["מתיב", "רב", "הונא", "בר", "יהודה"]

abbrev objector := «rav-huna-bar-yehuda»
abbrev accepts (low high tolerance : Nat) := high ≤ low + tolerance

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "הונא", "בר", "יהודה"]) ∧
    (objector = «rav-huna-bar-yehuda» ∧ words.take 1 = ["מתיב"] ∧ words.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "הונא", "בר", "יהודה"]) ∧
    ((accepts 2 3 t ∧ ¬ accepts 3 5 t) ↔ t = 1) := by
  refine ⟨by decide, ?_⟩
  unfold accepts
  omega

end Talmud.HunaBarYehudasNewMoonObjection
