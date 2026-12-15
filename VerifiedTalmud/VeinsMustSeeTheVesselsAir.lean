import VerifiedTalmud.Catalog
/-! 25b:1. They must see the airspace of the vessel; flags: the veins see it, the blood spurts. Rav Asi, who transmits it, is left unnamed. So that all the blood enters it: spurting blood is lost when the veins do not face the vessel. -/
namespace Talmud.VeinsMustSeeTheVesselsAir
open Catalog

def words : List String := ["ורידין", "לתוך", "הכלי", "איתמר", "נמי", "אמר", "רב", "אסי", "אמר", "רבי", "יוחנן", "ורידין", "צריך", "שיראו", "אויר", "כלי"]

abbrev bloodCollected (veinsSeeAir spurts : Bool) : Bool := veinsSeeAir || !spurts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["ורידין", "צריך", "שיראו", "אויר", "כלי"]) ∧
    (bloodCollected true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["ורידין", "לתוך", "הכלי"]) ∧
    (bloodCollected false true = false ∧ bloodCollected false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VeinsMustSeeTheVesselsAir
