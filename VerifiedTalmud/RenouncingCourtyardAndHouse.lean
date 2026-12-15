import VerifiedTalmud.Catalog
/-! 26b:10–11. The first flag marks renouncing the courtyard, the second an explicit refusal to renounce the house. If the reason is only a presumption, an explicit refusal keeps the house unrenounced. The first flag marks the refusal, the second that house and courtyard cannot be separated. On this reason his refusal is of no effect. -/
namespace Talmud.RenouncingCourtyardAndHouse
open Catalog

def paragraph10 : List String := ["טעמא", "דר\"א", "משום", "דקסבר", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "ביטל", "והאי", "אמר", "אנא", "לא", "מבטילנא"]
def paragraph11 : List String := ["או", "דילמא", "טעמא", "דר\"א", "משום", "דבית", "בלא", "חצר", "לא", "עבידי", "אינשי", "דדיירי", "וכי", "קאמר", "לא", "מבטילנא", "לאו", "כל", "כמיניה", "אע\"ג", "דאמר", "דיירנא", "לאו", "כלום", "קאמר"]

def words : List String := paragraph10 ++ paragraph11
abbrev houseRenounced (courtyardRenounced explicitRefusal : Bool) : Bool := courtyardRenounced && !explicitRefusal
abbrev refusalCounts (refused inseparable : Bool) : Bool := refused && !inseparable

theorem textualCase (c : Bool) :
    ((words.drop 10).take 5 = ["והאי", "אמר", "אנא", "לא", "מבטילנא"]) ∧
    (houseRenounced c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    ((words.drop 20).take 7 = ["דבית", "בלא", "חצר", "לא", "עבידי", "אינשי", "דדיירי"]) ∧
    (refusalCounts r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RenouncingCourtyardAndHouse
