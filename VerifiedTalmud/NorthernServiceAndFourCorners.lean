import VerifiedTalmud.Catalog
/-! 52b:18. For the communal goats, collection must also be northern and use a service vessel. Number the four corners one through four and record one entry per application. -/
namespace Talmud.NorthernServiceAndFourCorners
open Catalog

def words : List String := ["מתני׳", "חטאות", "הצבור", "והיחיד", "אלו", "הן", "חטאות", "הצבור", "שעירי", "ראשי", "חדשים", "ושל", "מועדות", "שחיטתן", "בצפון", "וקיבול", "דמן", "בכלי", "שרת", "בצפון", "ודמן", "טעון", "ארבע", "מתנות", "על", "ארבע", "קרנות", "כיצד"]

abbrev site (slaughter collection vessel : Bool) := slaughter && collection && vessel
abbrev complete (hits : List Nat) := hits.length = 4 ∧ hits.Nodup

theorem textualCase (c v : Bool) :
    ((words.drop 13).take 7 = ["שחיטתן", "בצפון", "וקיבול", "דמן", "בכלי", "שרת", "בצפון"]) ∧
    (site true c v = true ↔ c = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence  :
    ((words.drop 20).take 7 = ["ודמן", "טעון", "ארבע", "מתנות", "על", "ארבע", "קרנות"]) ∧
    (complete [1,2,3,4] ∧ ¬ complete [1,2,3,3]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NorthernServiceAndFourCorners
