import VerifiedTalmud.Catalog
/-! 43a:5. The flag says whether Rabba’s view is applied. Where they collected land. -/
namespace Talmud.MoneyOrLandCollected
open Catalog

def words : List String := ["ונוקמה", "לרבה", "כגון", "שגבו", "מעות", "ולר\"נ", "כגון", "שגבו", "קרקע"]

abbrev collected2420 (rabba : Bool) : String := if rabba then "money" else "land"

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["ונוקמה", "לרבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["ולר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["ונוקמה", "לרבה", "כגון", "שגבו", "מעות"]) ∧
    (collected2420 true = "money") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["ולר\"נ", "כגון", "שגבו", "קרקע"]) ∧
    (collected2420 false = "land") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyOrLandCollected
