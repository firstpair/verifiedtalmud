import VerifiedTalmud.Catalog
/-! 36a:1. The flags mark that he spoke and that he spoke between donning the arm and the head phylacteries. Rav Ḥisda requires a new blessing only in that case. Same flags. Having spoken between them, he blesses again. -/
namespace Talmud.RavHisdaOnSpeakingBetweenPhylacteries
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "סח", "בין", "תפילה", "לתפילה", "חוזר", "ומברך"]

abbrev blessAgain (spoke betweenThem : Bool) : Bool := spoke && betweenThem

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 4 = ["סח", "בין", "תפילה", "לתפילה"]) ∧
    (blessAgain s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 2 = ["חוזר", "ומברך"]) ∧
    (blessAgain true true = true ∧ blessAgain false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavHisdaOnSpeakingBetweenPhylacteries
