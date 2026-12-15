import VerifiedTalmud.Catalog
/-! 57b:1. Compare the liquids in isolation for susceptible flour. Potential does not entail actual leavening. Take necessary water as permitted and ordinary oil as present. Test the dough before any actual leavening. -/
namespace Talmud.WaterInTheLibationMealOffering
open Catalog

def words : List String := ["ומי", "פירות", "אין", "מחמיצין", "אמר", "ריש", "לקיש", "אומר", "היה", "רבי", "יוסי", "הגלילי", "מנחת", "נסכים", "מגבלה", "במים", "וכשרה"]

abbrev canLeaven (water juice : Bool) := water || (juice && false)
abbrev fit (water needed : Bool) := !water || needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 9).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 4 = ["ומי", "פירות", "אין", "מחמיצין"]) ∧
    (canLeaven w true = canLeaven w false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 12).take 5 = ["מנחת", "נסכים", "מגבלה", "במים", "וכשרה"]) ∧
    ((fit w true && canLeaven w true) = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WaterInTheLibationMealOffering
