import VerifiedTalmud.Catalog

namespace Talmud.PresentationDistinction
open Catalog

/- SOURCE: Chullin 90b:4–8.
MODELING: For the disputed portion of the burnt offering, distinguish bringing up from offering. The Gemara reconciles intact presentation with Rav Huna's restriction to permitted material. Allowed refers to consumption. No converse for allowed material is presumed. -/

def restriction (p : Person) (allowed : Prop) (offered : Prop) := p=«rav-huna» ∧ (offered → allowed)

def presentation (raised : Prop) := raised

def strongReading (raised : Prop) (offered : Prop) := raised → offered

theorem readingTheBaraita (allowed : Prop) (raised : Prop) (offered : Prop) : ¬allowed → presentation raised → (restriction «rav-huna» allowed offered ↔ ¬strongReading raised offered) := by
  unfold restriction presentation strongReading at *
  grind

theorem limitOfExclusion (allowed : Prop) (raised : Prop) (offered : Prop) : ¬allowed → (restriction «rav-huna» allowed offered ∧ strongReading raised offered → ¬raised) ∧ (restriction «rav-huna» allowed False ∧ presentation True) := by
  unfold restriction presentation strongReading at *
  grind

end Talmud.PresentationDistinction
