import VerifiedTalmud.Catalog
/-! 87b:16. In the question addressed to Rav Ḥisda, both proposed principles cover the loaves assigned to the Table. Count the handful as unsuitable for the Table. Keep this preliminary dilemma separate from the later distinction between offering and disqualification. -/
namespace Talmud.TheTableAndTheUnassignedHandful
open Catalog

def words : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "שלחן", "מהו", "שיקדש", "קמצים", "בגודש", "שלו", "מדמקדש", "לחם", "קמצים", "נמי", "מקדש", "או", "דלמא", "דחזי", "ליה", "מקדש", "דלא", "חזי", "ליה", "לא", "מקדש"]

abbrev sanctifies1362 (onlySuitable suitable : Bool) := !onlySuitable || suitable

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase (rule : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 5 = ["מדמקדש", "לחם", "קמצים", "נמי", "מקדש"]) ∧
    (sanctifies1362 rule true = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem consequence (fits : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 8 = ["דחזי", "ליה", "מקדש", "דלא", "חזי", "ליה", "לא", "מקדש"]) ∧
    (sanctifies1362 true fits ≠ sanctifies1362 false fits ↔ fits = false) := by
  refine ⟨by decide, ?_⟩
  cases fits <;> decide

end Talmud.TheTableAndTheUnassignedHandful
