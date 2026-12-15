import VerifiedTalmud.Catalog
/-! 21b:1. Model the specific cause stated for the other basket while allowing independent impediments. Compare otherwise identical fruit with and without the stated defect. -/
namespace Talmud.TheInedibleBasketOfFigs
open Catalog

def words : List String := ["הבכורות", "והדוד", "(ה)", "אחד", "תאנים", "רעות", "מאד", "אשר", "לא", "תאכלנה", "מרוע"]

abbrev edible (ruined otherBarrier : Bool) := !ruined && !otherBarrier

theorem textualCase (b : Bool) :
    ((words.drop 4).take 7 = ["תאנים", "רעות", "מאד", "אשר", "לא", "תאכלנה", "מרוע"]) ∧
    (edible true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 7).take 4 = ["אשר", "לא", "תאכלנה", "מרוע"]) ∧
    (edible true b ≠ edible false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheInedibleBasketOfFigs
