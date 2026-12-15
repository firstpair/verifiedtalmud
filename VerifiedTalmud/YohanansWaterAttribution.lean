import VerifiedTalmud.Catalog
import VerifiedTalmud.WaterAndDetachment
/-! 58b:9. The attribution ends the page. Import Rabbi Yohanan’s public-water rule from 59a and apply its stated implication. The implication alone permits either conclusion for private water. The further inference on 59a needs additional premises. -/
namespace Talmud.YohanansWaterAttribution
open Catalog

def words : List String := ["רבי", "יוחנן", "לטעמיה"]

abbrev rule := Talmud.WaterAndDetachment.rule «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (p f : Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["רבי", "יוחנן", "לטעמיה"]) ∧
    (rule p f → p → ¬ f) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h.2

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["רבי", "יוחנן", "לטעמיה"]) ∧
    (rule False True ∧ rule False False) := by
  refine ⟨by decide, ?_⟩
  simp [rule,Talmud.WaterAndDetachment.rule]

end Talmud.YohanansWaterAttribution
