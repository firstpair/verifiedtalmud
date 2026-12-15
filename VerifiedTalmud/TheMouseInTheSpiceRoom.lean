import VerifiedTalmud.Catalog
/-! 36b:7. The initial hypothesis conditions removal of the offensive object on taking its vessel too. The direct case is the offensive mouse removed by its tail. No general permission for other objects is inferred. -/
namespace Talmud.TheMouseInTheSpiceRoom
open Catalog

def words : List String := ["סבור", "מינה", "גרף", "של", "רעי", "אגב", "מנא", "אין", "בפני", "עצמו", "לא", "ת\"ש", "דההוא", "עכברתא", "דאשתכח", "בי", "אספרמקי", "דרב", "אשי", "אמר", "להו", "רב", "אשי", "נקטה", "בצוציתה", "ואפקוה:"]

abbrev initial (vessel : Bool) := vessel
abbrev corrected (vessel directCase : Bool) := vessel || directCase

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 9 = ["גרף", "של", "רעי", "אגב", "מנא", "אין", "בפני", "עצמו", "לא"]) ∧
    (initial v = false ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 6 = ["עכברתא", "דאשתכח", "בי", "אספרמקי", "דרב", "אשי"] ∧
     (words.drop 23).take 3 = ["נקטה", "בצוציתה", "ואפקוה:"]) ∧
    (corrected v true ≠ initial v ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheMouseInTheSpiceRoom
