import VerifiedTalmud.Catalog

namespace Talmud.WombSanctity
open Catalog

/- SOURCE: Arakhin 29a:23.
MODELING: Ishmael’s reply distinguishes independently acquired sanctity from a separate verbal duty. Make the bridge from sufficiency to exemption explicit. -/

def automatic (p : Person) (declared : Prop) (holy : Prop) := p=«rabbi-yishmael-b-elisha» ∧ holy ∧ ¬declared

def bridge (declared : Prop) (holy : Prop) (required : Prop) := (holy ∧ ¬declared) → ¬required

theorem noConstitutiveDeclaration (declared : Prop) (holy : Prop) : automatic «rabbi-yishmael-b-elisha» declared holy → ¬(holy → declared) := by
  unfold automatic at *
  grind

theorem independentDuty (declared : Prop) (holy : Prop) (required : Prop) : automatic «rabbi-yishmael-b-elisha» declared holy → (bridge declared holy required ↔ ¬required) := by
  unfold automatic bridge at *
  grind

end Talmud.WombSanctity
