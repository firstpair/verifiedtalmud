import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 18a:7-11. Rabbi Akiva permits boards except at a private cistern. Rabbi Yehuda ben Bava limits them to public wells.
MODEL: Represent public access and a spring-fed well separately. Ignore other construction conditions.
-/
namespace Talmud.WaterAccess
open Catalog

def test (v : Person) (publicUse well : Prop) := (v=«rabbi-akiva» ∧ (publicUse ∨ well)) ∨ (v=«rabbi-yehudah-b-bava» ∧ publicUse ∧ well)

theorem dispute (p w : Prop) :
    (test «rabbi-akiva» p w ∧ ¬test «rabbi-yehudah-b-bava» p w) ↔ ¬(p ↔ w) := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-bava»] at * <;> grind

theorem categorical (w : Prop) :
    (∀ p, test «rabbi-akiva» p w) ↔ w := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-bava»]
  exact ⟨fun h => (h False).resolve_left id, fun h _ => Or.inr h⟩

end Talmud.WaterAccess
