import VerifiedTalmud.Catalog
/-! 5a:20. The flags mark carrying out and bringing in. Rav Ashi says the tanna calls bringing in carrying out as well, so either counts. Rav Ashi. -/
namespace Talmud.BringingInIsCarryingOut
open Catalog

def words : List String := ["והא", "יציאות", "קתני", "אמר", "רב", "אשי", "תנא", "הכנסה", "נמי", "הוצאה", "קרי", "לה", "ממאי"]

abbrev counted (carryOut bringIn : Bool) : Bool := carryOut || bringIn
abbrev explainer : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["הכנסה", "נמי", "הוצאה", "קרי", "לה"]) ∧
    (counted false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["אמר", "רב", "אשי", "תנא"]) ∧
    (explainer = «rav-ashi» ∧ counted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BringingInIsCarryingOut
