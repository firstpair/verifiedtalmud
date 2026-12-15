import VerifiedTalmud.Catalog
/-! 31b:5. The first flag marks an old High Priest, the second a delicate one. Either one suffices for the hot water to be prepared. The numbers are temperatures of the hot and the cold water, mixed in equal measure. The mixture is never colder than the cold water and never hotter than the hot, so the chill is tempered. -/
namespace Talmud.WarmedWaterForTheAgedHighPriest
open Catalog

def words : List String := ["אם", "היה", "כ\"ג", "זקן", "או", "איסטניס", "מחמין", "לו", "חמין", "ומטילין", "לתוך", "הצונן", "כדי", "שתפיג", "צינתן"]

abbrev warmed (old delicate : Bool) : Bool := old || delicate
abbrev mixed (hot cold : Nat) : Nat := (hot + cold) / 2

theorem textualCase (o d : Bool) :
    ((words.drop 0).take 6 = ["אם", "היה", "כ\"ג", "זקן", "או", "איסטניס"]) ∧
    (warmed o d = false ↔ o = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (h c : Nat) :
    ((words.drop 9).take 6 = ["ומטילין", "לתוך", "הצונן", "כדי", "שתפיג", "צינתן"]) ∧
    (c ≤ h → c ≤ mixed h c ∧ mixed h c ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold mixed
  omega

end Talmud.WarmedWaterForTheAgedHighPriest
