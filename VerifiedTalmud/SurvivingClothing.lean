import VerifiedTalmud.Catalog

namespace Talmud.SurvivingClothing
open Catalog
set_option autoImplicit false

def retain (p : Person) (v e k : Nat) := p=«rav-nachman-b-yaakov» ∧ (e≤v ∧ k=e)

theorem forfeiture (v e k : Nat) (x : retain «rav-nachman-b-yaakov» v e k) : (v-k=v ↔ e=0) ∧ (k>0 → v-k<v) := by
  unfold retain at *
  grind

theorem separate_loss (v e k w : Nat) (x : retain «rav-nachman-b-yaakov» v e k) (y : retain «rav-nachman-b-yaakov» v w k) : e=w ∧ v-e+k=v := by
  unfold retain at *
  grind

end Talmud.SurvivingClothing
