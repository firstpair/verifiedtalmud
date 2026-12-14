import VerifiedTalmud.Catalog
/-! 46a:11–14. The first flag says the ruling follows Rav, the second that the buyer is known to buy oxen only for plowing. Rav voids the sale; Shmuel lets the seller say he sold it for slaughter, unless the buyer’s purpose is known. The numbers are the price of a slaughter ox and of a plow ox. When meat became dear and the two prices are equal, the price paid shows nothing, and Rav and Shmuel disagree. -/
namespace Talmud.GoringOxSoldAsAMistake
open Catalog

def paragraph11 : List String := ["אי", "נמי", "לכי", "הא", "דאתמר", "המוכר", "שור", "לחבירו", "ונמצא", "נגחן", "רב", "אמר", "הרי", "זה", "מקח", "טעות", "ושמואל", "אמר", "יכול", "שיאמר", "לו", "לשחיטה", "מכרתיו", "לך"]
def paragraph12 : List String := ["אמאי", "וניחזי", "אי", "גברא", "דזבין", "לרדיא", "אי", "גברא", "דזבין", "לנכסתא", "לא", "צריכא", "בגברא", "דזבין", "להא", "ולהא"]
def paragraph13 : List String := ["וניחזי", "אי", "דמי", "רדיא", "לרדיא", "אי", "דמי", "נכסתא", "לנכסתא"]
def paragraph14 : List String := ["לא", "צריכא", "דאוקיר", "בישרא", "וקאי", "בדמי", "רדיא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev mistakenSale (followsRav boughtForPlowing : Bool) : Bool := followsRav || boughtForPlowing
abbrev undecided (meatPrice plowPrice : Nat) : Bool := meatPrice == plowPrice

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 3 = ["רב", "אמר", "הרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 14 = ["רב", "אמר", "הרי", "זה", "מקח", "טעות", "ושמואל", "אמר", "יכול", "שיאמר", "לו", "לשחיטה", "מכרתיו", "לך"]) ∧
    (mistakenSale r p = false ↔ r = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 7 = ["לא", "צריכא", "דאוקיר", "בישרא", "וקאי", "בדמי", "רדיא"]) ∧
    (undecided 10 10 = true ∧ undecided 8 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoringOxSoldAsAMistake
