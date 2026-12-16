import VerifiedTalmud.Catalog
/-! 24b:8. The list covers the sun, moon, stars and constellations in the cited objection. Fix one of the listed images. The baraita adds making as an independent ground, so a worship-only test misses the case of mere manufacture. -/
namespace Talmud.TheCelestialImageObjection
open Catalog

def words : List String := ["ועשייה", "גרידתא", "מי", "שרי", "והתניא", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשיי", "המשמשין", "לפני", "כגון", "חמה", "ולבנה", "כוכבים", "ומזלות"]

abbrev examples213 := words.drop 15
abbrev barred213 (making worship : Bool) := making || worship

theorem textualCase  :
    ((words.drop 14).take 5 = ["כגון", "חמה", "ולבנה", "כוכבים", "ומזלות"]) ∧
    (examples213 = ["חמה","ולבנה","כוכבים","ומזלות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 0).take 4 = ["ועשייה", "גרידתא", "מי", "שרי"] ∧
     (words.drop 8).take 6 = ["לא", "תעשון", "כדמות", "שמשיי", "המשמשין", "לפני"]) ∧
    (barred213 m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheCelestialImageObjection
