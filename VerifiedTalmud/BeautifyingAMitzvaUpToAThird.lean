import VerifiedTalmud.Catalog
/-! 9b:4. Up to a third of the basic cost: for a base of ninety and an extra fifty, thirty. It comes from the Holy One, blessed be He, so the loss never exceeds a third. -/
namespace Talmud.BeautifyingAMitzvaUpToAThird
open Catalog

def words : List String := ["במערבא", "אמרי", "משמיה", "דרבי", "זירא", "עד", "שליש", "משלו", "מכאן", "ואילך", "משל", "הקב\"ה"]

abbrev fromOwn (extra base : Nat) : Nat := min extra (base / 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 3 = ["משמיה", "דרבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 5).take 3 = ["עד", "שליש", "משלו"]) ∧
    (fromOwn 50 90 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e b : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 4 = ["מכאן", "ואילך", "משל", "הקב\"ה"]) ∧
    (fromOwn e b ≤ b / 3) := by
  refine ⟨by decide, ?_⟩
  unfold fromOwn
  omega

end Talmud.BeautifyingAMitzvaUpToAThird
