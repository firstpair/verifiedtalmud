import VerifiedTalmud.Catalog
/-! 118b:1. The edition explains the phrase as teaching the lamb to wander outside. An owner unaware of the change may miss the need for extra supervision. Notification removes the information gap regardless of the animal’s behavior. The model does not guarantee the animal’s future safety. -/
namespace Talmud.TheLambLearnsToStray
open Catalog

def words : List String := ["מ\"ט", "דרב", "חסדא", "הואיל", "ואנקטה", "נגרי", "ברייתא"]

abbrev supervisionGap (learned unaware : Bool) := learned && unaware

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["מ\"ט", "דרב", "חסדא"] ∧
     (words.drop 3).take 4 = ["הואיל", "ואנקטה", "נגרי", "ברייתא"]) ∧
    (supervisionGap true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 2 = ["נגרי", "ברייתא"]) ∧
    (supervisionGap l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheLambLearnsToStray
