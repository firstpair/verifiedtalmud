import VerifiedTalmud.Catalog
/-! 83a:4. On the sixteenth of Nisan; if the sixteenth falls on Shabbat, on the seventeenth. First flag: the day is Shabbat; second: it is a Festival. Burning leftovers overrides neither. -/
namespace Talmud.BurnLeftoversOnTheSixteenth
open Catalog

def words : List String := ["מתני׳", "העצמות", "והגידין", "והנותר", "ישרפו", "בששה", "עשר", "חל", "ט\"ז", "להיות", "בשבת", "ישרפו", "בי\"ז", "לפי", "שאינן", "דוחין", "לא", "את", "השבת", "ולא", "את", "י\"ט:"]

abbrev burnDay (sixteenthIsShabbat : Bool) : Nat := if sixteenthIsShabbat then 17 else 16
abbrev overrides (shabbat festival : Bool) : Bool := !(shabbat || festival)

theorem textualCase  :
    ((words.drop 4).take 9 = ["ישרפו", "בששה", "עשר", "חל", "ט\"ז", "להיות", "בשבת", "ישרפו", "בי\"ז"]) ∧
    (burnDay false = 16 ∧ burnDay true = 17) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s f : Bool) :
    ((words.drop 13).take 7 = ["לפי", "שאינן", "דוחין", "לא", "את", "השבת", "ולא"]) ∧
    (overrides false false = true ∧ overrides true f = false ∧ overrides s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.BurnLeftoversOnTheSixteenth
