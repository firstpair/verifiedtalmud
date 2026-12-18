import VerifiedTalmud.Catalog
import VerifiedTalmud.RelishPortion
/-! 30a:1. Abaye’s objection to Rav Yosef continues from 29b:15. Compare the two positive thresholds on one scale, holding all other conditions fixed. Apply the earlier two-meal model. Imposing the full portion from the Persian example excludes a stock sufficient for the smaller relish measure. -/
namespace Talmud.ThePoorPersonsClothAndThePersianMeal
open Catalog

def words : List String := ["אבל", "בגדי", "עשירים", "לעניים", "לא"]

abbrev applies1647 (minimum stock : Nat) := minimum ≤ stock
def inPassage (p : Person) : Bool := [«abaye»,«rav-yosef-b-chiyya»].contains p

theorem textualCase (poor rich n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אבל", "בגדי", "עשירים", "לעניים", "לא"]) ∧
    (applies1647 poor n ∧ ¬ applies1647 rich n ↔ poor ≤ n ∧ n < rich) := by
  refine ⟨by decide, ?_⟩
  unfold applies1647
  omega

theorem consequence (a b n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אבל", "בגדי", "עשירים", "לעניים", "לא"]) ∧
    (applies1647 (2*a) n ∧ ¬ Talmud.RelishPortion.enough «rav-yosef-b-chiyya» a b n ↔ 2*a ≤ n ∧ n < 2*b) := by
  refine ⟨by decide, ?_⟩
  simp [applies1647,Talmud.RelishPortion.enough,«rav-yosef-b-chiyya»,«rabbah-b-nachmani»]

end Talmud.ThePoorPersonsClothAndThePersianMeal
