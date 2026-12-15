import VerifiedTalmud.Catalog
/-! 13b:15–16. Represent the four services in the order cited, indexed from zero. Use only the three correspondences conceded at this stage of the argument. -/
namespace Talmud.VesselPlacementInTheServiceAnalogy
open Catalog

def paragraph15 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר"]
def paragraph16 : List String := ["בשלמא", "קומץ", "היינו", "שוחט", "מוליך", "היינו", "מוליך", "מקטיר", "נמי", "היינו", "זורק", "אלא", "נותן", "בכלי", "מאי", "ניהו"]

def words : List String := paragraph15 ++ paragraph16
abbrev mealStages := ["handful", "vessel", "convey", "burn"]
abbrev initialPairs := [("handful", "slaughter"), ("convey", "convey"), ("burn", "sprinkle")]

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 1).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "מרי"] ∧
     (words.drop 9).take 6 = ["כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר"]) ∧
    (mealStages[1]? = some "vessel" ∧ mealStages[2]? = some "convey") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 15).take 4 = ["בשלמא", "קומץ", "היינו", "שוחט"] ∧
     (words.drop 26).take 5 = ["אלא", "נותן", "בכלי", "מאי", "ניהו"]) ∧
    (mealStages.filter (fun s => !(initialPairs.map Prod.fst).contains s) = ["vessel"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselPlacementInTheServiceAnalogy
