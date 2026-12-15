import VerifiedTalmud.Catalog
/-! 44b:24. The list holds the days after salting named by the baraita: seven, seventeen and twenty-seven, each ending in seven. The first flag says the fish was roasted well, the second that one drank beer after it. Danger arises only from fish not roasted well, eaten without beer afterwards. -/
namespace Talmud.SaltedFishOnTheSeventhDays
open Catalog

def words : List String := ["תנו", "רבנן", "דג", "קטן", "מליח", "פעמים", "שהוא", "ממית", "בשבעה", "בשבעה", "עשר", "ובעשרים", "ושבעה", "ואמרי", "לה", "בעשרים", "ושלשה", "ולא", "אמרן", "אלא", "במטוי", "ולא", "מטוי", "אבל", "מטוי", "שפיר", "לית", "לן", "בה", "ודלא", "מטוי", "שפיר", "לא", "אמרן", "אלא", "דלא", "שתה", "בתריה", "שכרא", "אבל", "שתה", "בתריה", "שכרא", "לית", "לן", "בה:"]

abbrev dangerDays : List Nat := [7, 17, 27]
abbrev dangerous (wellRoasted drankBeer : Bool) : Bool := !wellRoasted && !drankBeer

theorem textualCase  :
    ((words.drop 7).take 6 = ["ממית", "בשבעה", "בשבעה", "עשר", "ובעשרים", "ושבעה"]) ∧
    (dangerDays.length = 3 ∧ dangerDays.all (fun d => d % 10 = 7) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r b : Bool) :
    ((words.drop 17).take 12 = ["ולא", "אמרן", "אלא", "במטוי", "ולא", "מטוי", "אבל", "מטוי", "שפיר", "לית", "לן", "בה"]) ∧
    (dangerous r b = true ↔ r = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.SaltedFishOnTheSeventhDays
