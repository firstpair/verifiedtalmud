import VerifiedTalmud.Catalog
import VerifiedTalmud.SharonDilution
/-! 76b:8. The sentence resumes at 77a. Import the three parts water recipe there and count all volumes in the same units. Use only Rava’s exact recipe from 77a. Allow the total to be any whole number of small units. -/
namespace Talmud.RavaIntroducesTheWineMeasure
open Catalog

def words : List String := ["אמר", "רבא", "אף", "אנן", "נמי"]

abbrev recipe := Talmud.SharonDilution.cup «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (w t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "אף", "אנן", "נמי"]) ∧
    (recipe w t ↔ t = 4*w) := by
  refine ⟨by decide, ?_⟩
  have h : «rava» ≠ «abaye» := by decide
  simp [recipe,Talmud.SharonDilution.cup,h]
  <;> omega

theorem consequence (w v t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["אף", "אנן", "נמי"]) ∧
    (recipe w t → recipe v t → w = v) := by
  refine ⟨by decide, ?_⟩
  have h : «rava» ≠ «abaye» := by decide
  simp [recipe,Talmud.SharonDilution.cup,h]
  <;> omega

end Talmud.RavaIntroducesTheWineMeasure
