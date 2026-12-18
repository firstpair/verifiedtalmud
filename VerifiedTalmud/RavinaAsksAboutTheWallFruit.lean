import VerifiedTalmud.Catalog
import VerifiedTalmud.FruitOnTheWallBetweenCourtyards
/-! 91b:13. The continuation at 92a:1 asks about Rabbi Yoḥanan. Under the reading that requires climbing, eating on the wall differs from eating while standing below. Compare the two readings discussed at 92a:2. Test only whether someone may eat under these restrictions. Bringing fruit to a courtyard is distinct from taking it into a house. -/
namespace Talmud.RavinaAsksAboutTheWallFruit
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי"]

abbrev objection1434 := Talmud.FruitOnTheWallBetweenCourtyards.paragraph1.take 5
abbrev eat1434 := Talmud.FruitOnTheWallBetweenCourtyards.mayEat

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רבינא", "לרב", "אשי"]) ∧
    (objection1434 = ["מי","אמר","ר'","יוחנן","הכי"] ∧ eat1434 true false ≠ eat1434 false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 3 = ["רבינא", "לרב", "אשי"]) ∧
    (eat1434 c h ≠ (!h) ↔ c = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.RavinaAsksAboutTheWallFruit
