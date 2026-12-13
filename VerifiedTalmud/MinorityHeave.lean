import VerifiedTalmud.Catalog

namespace Talmud.MinorityHeave
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:7:5.
MODELING: Contrast Samuel's proposed majority restriction with the example in Yohanan's name of one seah in ninety-nine ordinary units. Scale both by the same positive measure. -/

def majority (p : Person) (sacred : Nat) (ordinary : Nat) := p=«shmuel-(amora)» ∧ ordinary<sacred

def exampleCase (p : Person) (sacred : Nat) (ordinary : Nat) (unit : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<unit ∧ sacred=unit ∧ ordinary=99*unit

theorem counterexampleAtEveryScale (sacred : Nat) (ordinary : Nat) (unit : Nat) : exampleCase «rabbi-yochanan-b-napacha» sacred ordinary unit → 0<sacred ∧ ¬majority «shmuel-(amora)» sacred ordinary := by
  unfold majority exampleCase at *
  grind

theorem distanceFromMajority (sacred : Nat) (ordinary : Nat) (unit : Nat) : exampleCase «rabbi-yochanan-b-napacha» sacred ordinary unit → ∀ n, (majority «shmuel-(amora)» (sacred+n) ordinary ↔ 98*unit<n) := by
  unfold majority exampleCase at *
  grind

end Talmud.MinorityHeave
