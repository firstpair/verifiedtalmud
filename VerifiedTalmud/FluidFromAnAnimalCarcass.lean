import VerifiedTalmud.Catalog
/-! 50a:7–8. The flags mark fluid that comes from a person and fluid that comes from an animal. Abaye asked Rabba whether the category extends to animals; that fluid from a person imparts impurity is a received tradition. The flags mark a carcass still fit for a stranger and one still fit for a dog. On the view that severe impurity lasts only while the carcass is fit for a stranger, once it is unfit for him the severe impurity is gone. -/
namespace Talmud.FluidFromAnAnimalCarcass
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "אביי", "מרבה", "יש", "נצל", "לבהמה", "או", "אין", "נצל", "לבהמה", "מי", "אמרינן", "גמירי", "נצל", "דאתי", "מאדם", "אבל", "דאתי", "מבהמה", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph8 : List String := ["הניחא", "למאן", "דאמר", "טומאה", "חמורה", "עד", "לגר", "וטומאה", "קלה", "עד", "לכלב", "שפיר"]

def words : List String := paragraph7 ++ paragraph8
abbrev fluidImpure (fromPerson fromAnimal : Bool) : Bool := fromPerson || fromAnimal
abbrev severeImpurity (fitForStranger fitForDog : Bool) : Bool := fitForStranger && (fitForDog || fitForStranger)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["מרבה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 4 = ["גמירי", "נצל", "דאתי", "מאדם"]) ∧
    (fluidImpure true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 4 = ["וטומאה", "קלה", "עד", "לכלב"]) ∧
    (severeImpurity false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FluidFromAnAnimalCarcass
