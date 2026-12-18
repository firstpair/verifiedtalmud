import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LiquidMeasureLimits
open Catalog
set_option autoImplicit false

def measure (p : Person) (v x s : Prop) := p=«shmuel-(amora)» ∧ ((s → (v ↔ x)))

def attribution4 : List String := ["ואף", "שמואל", "סבר", "לה", "להא", "דרב", "דתנן", "כלי", "הלח", "מקדשין", "את", "הלח", "ומדות", "היבש", "מקדשין", "את", "היבש", "ואין", "כלי", "הלח", "מקדשין", "את", "היבש", "ולא", "מדות", "היבש", "מקדשין", "את", "הלח"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution4.drop 5).take 1 = ["דרב"]) else
  false

theorem wrongType (v x s : Prop) (h : measure «shmuel-(amora)» v x s) (k : v≠x) : (participant «rav» = true) ∧
    (¬s) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

theorem transfer (v w x : Prop) (h : measure «shmuel-(amora)» v x True) (k : measure «shmuel-(amora)» w x True) : (participant «rav» = true) ∧
    ((v ↔ w) ∧ ¬measure «shmuel-(amora)» (¬v) x True) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

end Talmud.LiquidMeasureLimits
