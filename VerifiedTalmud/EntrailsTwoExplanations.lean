import VerifiedTalmud.Catalog
/-! 68a:9. Record true for piercing with a knife and false for pressing out their contents. Both mention a knife. They differ in what is done with it. -/
namespace Talmud.EntrailsTwoExplanations
open Catalog

def words : List String := ["ומיחוי", "קרביו", "וכו':", "מאי", "מיחוי", "קרביו", "רב", "הונא", "אמר", "שמנקבן", "בסכין", "(רב)", "חייא", "בר", "רב", "אמר", "שירקא", "דמעייא", "דנפקא", "אגב", "דוחקא", "דסכינא"]

abbrev pierced (p : Person) : Option Bool := if p = «rav-huna» then some true else if p = «rav-hiyya-b-rav» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 12).take 4 = ["חייא", "בר", "רב", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 6).take 5 = ["רב", "הונא", "אמר", "שמנקבן", "בסכין"]) ∧
    (pierced «rav-huna» = some true ∧ pierced «rav-hiyya-b-rav» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 16).take 6 = ["שירקא", "דמעייא", "דנפקא", "אגב", "דוחקא", "דסכינא"]) ∧
    (pierced «rav-huna» ≠ pierced «rav-hiyya-b-rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EntrailsTwoExplanations
