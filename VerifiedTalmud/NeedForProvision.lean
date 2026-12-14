import VerifiedTalmud.Catalog

namespace Talmud.NeedForProvision
open Catalog

/- SOURCE: Menachot 21b:13.
MODELING: Mordekhai reports restriction of necessity to Ben Bukhri's position. Use the translation's exemption characterization. Model necessity as access with no ordinary entitlement, not a claim that everyone exempt lacks access. -/

def limitRule (p : Person) (exempt : Prop) (needed : Prop) := p=«rav-mordekhai» ∧ (needed → exempt)

def need (needed : Prop) (ordinary : Prop) (access : Prop) := needed ↔ access ∧ ¬ordinary

theorem ordinaryRoute (exempt : Prop) (needed : Prop) (ordinary : Prop) (access : Prop) : limitRule «rav-mordekhai» exempt needed → need needed ordinary access → ¬exempt → access → ordinary := by
  unfold limitRule need at *
  grind

theorem noConverse (exempt : Prop) (access : Prop) : exempt → access → (limitRule «rav-mordekhai» exempt False ∧ need False True access) ∧ (limitRule «rav-mordekhai» exempt True ∧ need True False access) := by
  unfold limitRule need at *
  grind

end Talmud.NeedForProvision
