import VerifiedTalmud.Catalog
/-! 70b:3–4. Then everyone is certainly impure and immersing the knife would be pointless. The Nasi was dying on the thirteenth. A knife involves one doubt and is immersed; a cleaver involves two doubts and is not. -/
namespace Talmud.KnifeImmersedForTheDyingNasi
open Catalog

def paragraph3 : List String := ["דמית", "נשיא", "דמית", "נשיא", "אימת", "אילימא", "דמית", "בשלשה", "עשר", "סכין", "למה", "לי", "דמטבליה", "ואלא", "דמית", "בארבעה", "עשר", "מאי", "שנא", "סכין", "דמטביל", "ומאי", "שנא", "קופיץ", "דלא", "מטביל", "לה"]
def paragraph4 : List String := ["לא", "צריכא", "דנשיא", "גוסס", "בשלשה", "עשר", "סכין", "דחד", "ספיקא", "מטביל", "לה", "קופיץ", "דתרי", "ספיקי", "לא", "מטביל", "לה"]

def words : List String := paragraph3 ++ paragraph4
abbrev immerseUseful (diedOn13 : Bool) : Bool := !diedOn13
abbrev immerses (doubts : Nat) : Bool := decide (doubts ≤ 1)

theorem textualCase  :
    ((words.drop 5).take 8 = ["אילימא", "דמית", "בשלשה", "עשר", "סכין", "למה", "לי", "דמטבליה"]) ∧
    (immerseUseful true = false ∧ immerseUseful false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 11 = ["סכין", "דחד", "ספיקא", "מטביל", "לה", "קופיץ", "דתרי", "ספיקי", "לא", "מטביל", "לה"]) ∧
    (immerses 1 = true ∧ immerses 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnifeImmersedForTheDyingNasi
