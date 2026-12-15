import VerifiedTalmud.Catalog
/-! 9b:19. Three on the east bank and three in the Land of Israel, six in all, although far fewer tribes lived east of the Jordan. The first flag marks a region where murderers are common, the second a region with many tribes. Gilead had few tribes but many murderers, and that alone required as many cities. -/
namespace Talmud.MurderersCommonInGilead
open Catalog

def words : List String := ["בעבר", "הירדן", "תלת", "בארץ", "ישראל", "תלת", "אמר", "אביי", "בגלעד", "שכיחי", "רוצחים"]

abbrev refugeCities (east west : Nat) : Nat := east + west
abbrev needsMoreCities (murderersCommon manyTribes : Bool) : Bool := murderersCommon || manyTribes
abbrev explainer : Person := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["בעבר", "הירדן", "תלת", "בארץ", "ישראל", "תלת"]) ∧
    (refugeCities 3 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["אמר", "אביי", "בגלעד", "שכיחי", "רוצחים"]) ∧
    (explainer = «abaye» ∧ needsMoreCities true false = true ∧ needsMoreCities false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MurderersCommonInGilead
