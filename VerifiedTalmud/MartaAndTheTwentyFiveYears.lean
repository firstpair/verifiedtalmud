import VerifiedTalmud.Catalog
/-! 104a:12. Abaye asks Rav Yosef about an identical twenty-five-year limit for a poor woman and Marta. Under the proposed rule no elapsed year lies within one limit but beyond the other. A common count of years need not imply equal amounts. At different constant annual rates the twenty-five-year totals differ. The rates are a hypothetical comparison. -/
namespace Talmud.MartaAndTheTwentyFiveYears
open Catalog

def words : List String := ["גמ׳", "אמר", "ליה", "אביי", "לרב", "יוסף", "ענייה", "שבישראל", "עד", "עשרים", "וחמש", "שנים", "ומרתא", "בת", "בייתוס", "עד", "עשרים", "וחמש", "שנים"]

def sameLimit (poor marta : Nat) := poor = 25 ∧ marta = 25

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  if p = «marta-the-daughter-of-boethus» then decide ((words.drop 12).take 3 = ["ומרתא", "בת", "בייתוס"]) else
  false

theorem textualCase (p m t : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     (words.drop 6).take 13 = ["ענייה", "שבישראל", "עד", "עשרים", "וחמש", "שנים", "ומרתא", "בת", "בייתוס", "עד", "עשרים", "וחמש", "שנים"]) ∧
    (sameLimit p m → (t ≤ p ↔ t ≤ m)) := by
  refine ⟨by decide, ?_⟩
  unfold sameLimit
  omega

theorem consequence (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     (words.drop 6).take 6 = ["ענייה", "שבישראל", "עד", "עשרים", "וחמש", "שנים"] ∧
     (words.drop 12).take 7 = ["ומרתא", "בת", "בייתוס", "עד", "עשרים", "וחמש", "שנים"]) ∧
    (a < b → 25*a < 25*b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MartaAndTheTwentyFiveYears
