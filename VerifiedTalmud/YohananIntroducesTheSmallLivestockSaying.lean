import VerifiedTalmud.Catalog
import VerifiedTalmud.SheepEnrichLukewarmCup
/-! 84a:25. The continuation at 84b:1 names small livestock. Rav Ḥisda then supplies a scriptural wordplay. Distinguish the opening maxim from its explanation. Read the imported predicate as meeting the maxim’s two conditions. It makes no prediction about returns. -/
namespace Talmud.YohananIntroducesTheSmallLivestockSaying
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן"]

abbrev advice1342 := Talmud.SheepEnrichLukewarmCup.paragraph1
abbrev follows1342 := Talmud.SheepEnrichLukewarmCup.prospers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (advice1342.take 8 = ["הרוצה","שיתעשר","יעסוק","בבהמה","דקה","אמר","רב","חסדא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (wants raises : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["רבי", "יוחנן"]) ∧
    (follows1342 wants raises = true ↔ wants = true ∧ raises = true) := by
  refine ⟨by decide, ?_⟩
  cases wants <;> cases raises <;> decide

end Talmud.YohananIntroducesTheSmallLivestockSaying
