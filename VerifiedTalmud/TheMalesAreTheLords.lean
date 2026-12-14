import VerifiedTalmud.Catalog
/-! 9a:8–10. The number counts males born together, the flags say the animal is kosher and that simultaneous birth can be established. Abaye relies on “the males are the Lord’s”. Rabbi Yosei HaGelili holds it possible to be precise, yet for a donkey the owner gives one lamb; Abaye says the plural verse applies only to kosher animals. -/
namespace Talmud.TheMalesAreTheLords
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "אפילו", "תימא", "רבי", "יוסי", "הגלילי", "שאני", "התם", "דכתיב", "(שמות", "יג,", "יב)", "הזכרים", "לה'"]
def paragraph9 : List String := ["וליגמר", "מיניה", "הא", "מיעט", "רחמנא", "הזכרים"]
def paragraph10 : List String := ["איכא", "דאמרי", "לימא", "דלא", "כרבי", "יוסי", "הגלילי", "דאי", "רבי", "יוסי", "הגלילי", "האמר", "אפשר", "לצמצם", "אמר", "אביי", "אפי'", "תימא", "רבי", "יוסי", "הגלילי", "שאני", "התם", "דכתיב", "הזכרים", "לה'"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev lambsToPriest (males : Nat) (kosherAnimal canBePrecise : Bool) : Nat := if kosherAnimal && canBePrecise then males else min males 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "אפילו"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 28).take 4 = ["דאי", "רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 7 = ["אפילו", "תימא", "רבי", "יוסי", "הגלילי", "שאני", "התם"]) ∧
    (lambsToPriest 2 true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 28).take 7 = ["דאי", "רבי", "יוסי", "הגלילי", "האמר", "אפשר", "לצמצם"]) ∧
    (lambsToPriest 2 false true = 1 ∧ lambsToPriest 1 false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMalesAreTheLords
