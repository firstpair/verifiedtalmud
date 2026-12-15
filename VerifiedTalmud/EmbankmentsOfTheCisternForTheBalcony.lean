import VerifiedTalmud.Catalog
/-! 84a:7. Codes: 1 the balcony, 0 the courtyard. Embankments ten handbreadths high go to the balcony, lower ones to the courtyard. Rav Huna; anyone the model marks as giving the explanation is he. -/
namespace Talmud.EmbankmentsOfTheCisternForTheBalcony
open Catalog

def words : List String := ["תנן", "חוליית", "הבור", "והסלע", "שהן", "גבוהין", "עשרה", "למרפסת", "פחות", "מכאן", "לחצר", "אמר", "רב", "הונא", "לאותן", "הדרים", "במרפסת"]

abbrev userOf (height : Nat) : Nat := if 10 ≤ height then 1 else 0
abbrev explains (p : Person) : Bool := decide (p = «rav-huna»)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 4 = ["שהן", "גבוהין", "עשרה", "למרפסת"]) ∧
    (userOf 10 = 1 ∧ userOf 9 = 0 ∧ userOf 12 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 6 = ["אמר", "רב", "הונא", "לאותן", "הדרים", "במרפסת"]) ∧
    (∀ p : Person, explains p = true → p = «rav-huna») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.EmbankmentsOfTheCisternForTheBalcony
