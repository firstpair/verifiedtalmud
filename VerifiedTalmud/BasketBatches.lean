import VerifiedTalmud.Catalog

namespace Talmud.BasketBatches
open Catalog

/- SOURCE: Pesachim 48b:2–3.
MODELING: Rav Yosef answers Abaye by Eliezer’s basket combination. In quarter-log units each kefiza has size three. Fix an arbitrary threshold above one batch and assume all loaves in one qualifying basket. -/

def reaches (p : Person) (batches threshold : Nat) := p=Person.eliezer ∧ threshold≤3*batches

theorem step (n t : Nat) : reaches Person.eliezer (n+1) t ∧ ¬reaches Person.eliezer n t ↔ 1≤t-3*n ∧ t-3*n≤3 := by
  unfold reaches at *
  grind

theorem gain (n t : Nat) : reaches Person.eliezer n t ∧ ¬reaches Person.eliezer 1 t ↔ 3<t ∧ t≤3*n := by
  unfold reaches at *
  grind

end Talmud.BasketBatches
