import VerifiedTalmud.Catalog
/-! 12b:5. TEXT Distinguish the reported fulfillment from the preferred count. -/
namespace Talmud.ThanksgivingIdeal
open Catalog

def words : List String := ["וכי", "הא", "דאמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "לחמי", "תודה", "שאפאן", "בארבע", "חלות", "יצא", "והכתיב", "ארבעים", "למצווה"]

def amounts (p : Person) (actual ideal : Nat) := p = «shmuel-(amora)» ∧ words[8]? = some "שמואל" ∧
  words[12]? = some "בארבע" ∧ actual = 4 ∧ words[16]? = some "ארבעים" ∧ ideal = 40

theorem distinction : amounts «shmuel-(amora)» 4 40 ∧ words[14]? = some "יצא" ∧ words[17]? = some "למצווה" := by
  unfold amounts; decide

theorem perKind (a b n : Nat) (h : amounts «shmuel-(amora)» a b) : a*n = b ↔ n = 10 := by
  rw [h.2.2.2.1,h.2.2.2.2.2]; omega

end Talmud.ThanksgivingIdeal
