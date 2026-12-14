import VerifiedTalmud.Catalog
/-! 56a:13. By the light of the sun (medium 1); water is medium 2, and 0 stands for a method not stated in this paragraph. Rav Aḥa bar Ya’akov’s method follows on the next page. With water poured through the opening: a different method from Rav Sheizvi’s. -/
namespace Talmud.InspectingTheBrainMembrane
open Catalog

def words : List String := ["רב", "שיזבי", "בדיק", "בשימשא", "רב", "יימר", "בדיק", "במיא", "רב", "אחא", "בר", "יעקב", "בדיק"]

abbrev medium (inspector : Person) : Nat := if inspector = «rav-sheizvi» then 1 else if inspector = «rav-yeimar» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 0).take 2 = ["רב", "שיזבי"]) else
  if p = «rav-yeimar» then decide ((words.drop 4).take 2 = ["רב", "יימר"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 8).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["רב", "שיזבי", "בדיק", "בשימשא"]) ∧
    (medium «rav-sheizvi» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 4 = ["רב", "יימר", "בדיק", "במיא"]) ∧
    (medium «rav-yeimar» = 2 ∧ medium «rav-sheizvi» ≠ medium «rav-yeimar») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InspectingTheBrainMembrane
