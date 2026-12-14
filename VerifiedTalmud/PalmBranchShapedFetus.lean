import VerifiedTalmud.Catalog
/-! 24a:5. The first flag marks a formless lower body, the second arms and legs from the shoulders like branches. Together they describe the palm-branch shape. The flags are as before. Without the formless lower body the shape is not the one described, and the ruling of purity does not apply. -/
namespace Talmud.PalmBranchShapedFetus
open Catalog

def words : List String := ["ואמר", "רב", "גידל", "אמר", "רבי", "יוחנן", "המפלת", "כמין", "אפקתא", "דדיקלא", "אמו", "טהורה"]

abbrev motherPure (formlessLower limbsFromShoulders : Bool) := formlessLower && limbsFromShoulders

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 0).take 4 = ["ואמר", "רב", "גידל", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["אמר", "רבי", "יוחנן", "המפלת"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["המפלת", "כמין", "אפקתא", "דדיקלא"]) ∧
    (motherPure true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 2 = ["אמו", "טהורה"]) ∧
    (motherPure false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PalmBranchShapedFetus
