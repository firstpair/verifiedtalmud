import VerifiedTalmud.Catalog
/-! 47b:16. The first flag says the lung atrophied, the second that its membrane remains intact. Rav Naḥman: if the membrane remains, the animal is kosher. Plain רב נחמן is taken as rav-nachman-b-yaakov. The baraita rules the same, even where the membrane holds a quarter-log of fluid; only the membrane matters. -/
namespace Talmud.AtrophiedLungWithItsMembrane
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "ריאה", "שנימוקה", "וקרום", "שלה", "קיים", "כשרה", "תניא", "נמי", "הכי", "ריאה", "שנימוקה", "וקרום", "שלה", "קיים", "אפילו", "מחזקת", "רביעית", "כשרה", "ניטלה"]

abbrev kosherLung (atrophied membraneIntact : Bool) : Bool := !atrophied || membraneIntact

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 6 = ["ריאה", "שנימוקה", "וקרום", "שלה", "קיים", "כשרה"]) ∧
    (kosherLung a m = false ↔ a = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["אפילו", "מחזקת", "רביעית", "כשרה"]) ∧
    (kosherLung true true = true ∧ kosherLung true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AtrophiedLungWithItsMembrane
