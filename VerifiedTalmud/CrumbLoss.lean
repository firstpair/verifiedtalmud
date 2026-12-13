import VerifiedTalmud.Catalog

namespace Talmud.CrumbLoss
open Catalog

/- SOURCE: Shabbat 143a:7.
MODELING: Rabbi Yohanan's prohibition of deliberate loss even for crumbs below the olive measure. Represent the reported small case as sufficient only. -/

def guard (p : Person) (size : Nat) (olive : Nat) (intentional : Prop) (forbidden : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (0<size ∧ size<olive ∧ intentional → forbidden)

def cutoff (size : Nat) (olive : Nat) (forbidden : Prop) := forbidden → olive≤size

theorem refutingAMinimum (size : Nat) (olive : Nat) (intentional : Prop) (forbidden : Prop) : guard «rabbi-yochanan-b-napacha» size olive intentional forbidden → 0<size → size<olive → intentional → ¬cutoff size olive forbidden := by
  unfold guard cutoff at *
  grind

theorem necessaryQualification (size : Nat) (olive : Nat) (intentional : Prop) (forbidden : Prop) : guard «rabbi-yochanan-b-napacha» size olive intentional forbidden → cutoff size olive forbidden → 0<size → intentional → olive≤size := by
  unfold guard cutoff at *
  grind

end Talmud.CrumbLoss
