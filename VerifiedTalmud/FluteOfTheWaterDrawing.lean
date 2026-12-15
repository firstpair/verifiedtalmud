import VerifiedTalmud.Catalog
/-! 50a:6. On five or six days of Sukkot: the count drops when Shabbat falls among the intermediate days. The first flag marks Shabbat, the second the festival day. It overrides neither. -/
namespace Talmud.FluteOfTheWaterDrawing
open Catalog

def words : List String := ["מתני׳", "החליל", "חמשה", "וששה", "זהו", "החליל", "של", "בית", "השואבה", "שאינו", "דוחה", "לא", "את", "השבת", "ולא", "את", "יום", "טוב:"]

abbrev fluteDays (shabbatInside : Bool) : Nat := if shabbatInside then 5 else 6
abbrev overrides (shabbat yomTov : Bool) : Bool := !(shabbat || yomTov)

theorem textualCase  :
    ((words.drop 1).take 3 = ["החליל", "חמשה", "וששה"]) ∧
    (fluteDays true = 5 ∧ fluteDays false = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s y : Bool) :
    ((words.drop 9).take 5 = ["שאינו", "דוחה", "לא", "את", "השבת"]) ∧
    (overrides true y = false ∧ overrides s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.FluteOfTheWaterDrawing
