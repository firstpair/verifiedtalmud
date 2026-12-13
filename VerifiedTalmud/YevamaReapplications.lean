import VerifiedTalmud.Catalog
import VerifiedTalmud.YevamaAnalogy
/-! 96a:1–2. Compare the two alternatives here with the same formulas already quoted in 95b:13. They are alternatives, not cumulative rulings. -/
namespace Talmud.YevamaReapplications
open Catalog

def here : List String := ["דרב", "אמר", "הרי", "היא", "כאשת", "איש", "ומיפסלא", "בזנות", "ושמואל", "אמר", "אינה", "כאשת", "איש", "ולא", "מיפסלא", "בזנות", "וא\"נ", "בקדושין", "תופסין", "ביבמה", "קמיפלגי", "דרב", "אמר", "הרי", "היא", "כאשת", "איש", "ולא", "תפסי", "בה", "קדושין", "ושמואל", "אמר", "אינה", "כאשת", "איש", "ותפסי", "בה", "קדושין"]

open YevamaAnalogy
-- The last Rav clause has two extra words before Shmuel. Align his marker with index eight.
def secondReport := (here.drop 21).take 6 ++ here.drop 29
theorem unchanged (p : Person) (h : p = «rav» ∨ p = «shmuel-(amora)») :
    phrase here p = phrase words p ∧ phrase secondReport p = phrase words p := by
  rcases h with rfl|rfl <;> decide
theorem retained : married here «rav» ∧ ¬ married here «shmuel-(amora)» ∧
    married secondReport «rav» ∧ ¬ married secondReport «shmuel-(amora)» := by
  have d : «shmuel-(amora)» ≠ «rav» := by decide
  have h : ¬ married words «shmuel-(amora)» := fun z => d ((contrast «shmuel-(amora)»).mp z)
  unfold married at *
  rw [(unchanged «rav» (Or.inl rfl)).1,(unchanged «shmuel-(amora)» (Or.inr rfl)).1,(unchanged «rav» (Or.inl rfl)).2,(unchanged «shmuel-(amora)» (Or.inr rfl)).2]
  exact ⟨formulas.1,h,formulas.1,h⟩
theorem reversal : here[6]? = some "ומיפסלא" ∧ here[13]? = some "ולא" ∧
    here[27]? = some "ולא" ∧ here[36]? = some "ותפסי" ∧ married here «rav» ∧ ¬ married here «shmuel-(amora)» :=
  ⟨by decide,by decide,by decide,by decide,retained.1,retained.2.1⟩

end Talmud.YevamaReapplications
