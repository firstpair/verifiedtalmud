import VerifiedTalmud.Catalog
/-! 77a:1. The relevant moment is sunrise. On an illustrative timeline death at time one precedes sunrise at time two. Death strictly before sunrise makes the proposed divorce posthumous and invalid. Simultaneous events and other validity conditions are outside the inference. -/
namespace Talmud.SunriseAfterTheHusbandsDeath
open Catalog

def words : List String := ["לכי", "נפקא", "קאמר", "לה", "וכי", "מיית", "בליליא", "הוי", "גט", "לאחר", "מיתה"]

abbrev tooLate (death sunrise : Nat) := decide (death < sunrise)

theorem textualCase  :
    ((words.drop 0).take 4 = ["לכי", "נפקא", "קאמר", "לה"]) ∧
    (tooLate 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d s : Nat) :
    ((words.drop 4).take 7 = ["וכי", "מיית", "בליליא", "הוי", "גט", "לאחר", "מיתה"]) ∧
    (d < s → tooLate d s = true) := by
  refine ⟨by decide, ?_⟩
  simp [tooLate]

end Talmud.SunriseAfterTheHusbandsDeath
