import VerifiedTalmud.Catalog
/-! 12b:11–12. Refusing something that costs one nothing is the trait of Sodom, and the court compels. The flags mark the adjacent portion being worth more and the refusal costing them nothing. The brothers can say that land joined to his holding gains in value like the estate of bar Maryon, so refusing is not costless. The halakha follows Rav Yosef. -/
namespace Talmud.LandAlongTheFathersBorder
open Catalog

def paragraph11 : List String := ["ההוא", "דזבן", "ארעא", "אמצרא", "דבי", "נשיה", "כי", "קא", "פלגו", "אמר", "להו", "פליגו", "לי", "אמצראי", "אמר", "רבה", "כגון", "זה", "כופין", "על", "מדת", "סדום"]
def paragraph12 : List String := ["מתקיף", "לה", "רב", "יוסף", "אמרי", "ליה", "אחי", "מעלינן", "ליה", "עלויא", "כי", "נכסי", "דבי", "בר", "מריון", "והלכתא", "כרב", "יוסף"]

def words : List String := paragraph11 ++ paragraph12
abbrev compelledAsSodom (adjacentWorthMore refusalCostsThemNothing : Bool) := refusalCostsThemNothing && !adjacentWorthMore

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 3 = ["אמר", "רבה", "כגון"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 6 = ["כגון", "זה", "כופין", "על", "מדת", "סדום"]) ∧
    (compelledAsSodom false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 12 = ["אחי", "מעלינן", "ליה", "עלויא", "כי", "נכסי", "דבי", "בר", "מריון", "והלכתא", "כרב", "יוסף"]) ∧
    (compelledAsSodom true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LandAlongTheFathersBorder
