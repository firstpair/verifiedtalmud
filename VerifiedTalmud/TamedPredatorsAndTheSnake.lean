import VerifiedTalmud.Catalog
/-! 15b:22. The flags mark a wild predator and that it is tamed. When tamed it is not forewarned. The Mishnaic Rabbi Elazar is left unnamed because the plain name is ambiguous. The flags mark a snake and taming. A snake is always forewarned, tamed or not. -/
namespace Talmud.TamedPredatorsAndTheSnake
open Catalog

def words : List String := ["הזאב", "והארי", "והדוב", "והנמר", "והברדלס", "והנחש", "הרי", "אלו", "מועדין", "רבי", "אלעזר", "אומר", "בזמן", "שהן", "בני", "תרבות", "אינן", "מועדין", "והנחש", "מועד", "לעולם"]

abbrev forewarnedElazar (wild tame : Bool) : Bool := wild && !tame
abbrev forewarnedAny (snake tame : Bool) : Bool := snake || !tame

theorem textualCase (w t : Bool) :
    ((words.drop 12).take 6 = ["בזמן", "שהן", "בני", "תרבות", "אינן", "מועדין"]) ∧
    (forewarnedElazar w t = true → t = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 18).take 3 = ["והנחש", "מועד", "לעולם"]) ∧
    (forewarnedAny true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TamedPredatorsAndTheSnake
