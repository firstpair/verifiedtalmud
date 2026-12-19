import VerifiedTalmud.Catalog
/-! 81b:1. The flag says whether it faces the sun. Produce of the sun. -/
namespace Talmud.SunFacingPlace
open Catalog

def words : List String := ["ולא", "ממקום", "שהוא", "רואה", "את", "החמה", "שנאמר", "(דברים", "לג,", "יד)", "וממגד", "תבואות", "שמש:"]

abbrev takes3577 (sunny : Bool) : Bool := !sunny

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולא", "ממקום", "שהוא", "רואה", "את", "החמה"]) ∧
    (takes3577 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["וממגד", "תבואות", "שמש:"]) ∧
    (takes3577 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SunFacingPlace
