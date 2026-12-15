import VerifiedTalmud.Catalog
/-! 157b:4. Track only the existence objection with every other transfer condition assumed. Compare with a strict existence requirement. -/
namespace Talmud.MeirsFuturePropertyException
open Catalog

def words : List String := ["הא", "מני", "רבי", "מאיר", "היא", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]

abbrev passes (meir present : Bool) := present || meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 6 = ["אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (passes true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["הא", "מני", "רבי", "מאיר", "היא"]) ∧
    ((passes true p ≠ passes false p) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MeirsFuturePropertyException
