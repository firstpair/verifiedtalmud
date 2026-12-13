import VerifiedTalmud.Catalog

namespace Talmud.WageCeiling
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 2:4:10.
MODELING: Compare Eleazar Hisma's wage cap with the Sages' permission to exceed it, retaining the crop restriction in both tests. Values use one common unit. -/

def limited (p : Person) (wage : Nat) (eaten : Nat) (matching : Prop) := p=«rabbi-elazar-hisma» ∧ matching ∧ eaten≤wage

def uncapped (matching : Prop) := matching

theorem exactExcess (wage : Nat) (eaten : Nat) (matching : Prop) : uncapped matching ∧ ¬limited «rabbi-elazar-hisma» wage eaten matching ↔ matching ∧ wage<eaten := by
  unfold limited uncapped at *
  grind

theorem additionalConsumption (wage : Nat) (eaten : Nat) (more : Nat) (matching : Prop) : limited «rabbi-elazar-hisma» wage eaten matching → (limited «rabbi-elazar-hisma» wage (eaten+more) matching ↔ more≤wage-eaten) := by
  unfold limited at *
  grind

end Talmud.WageCeiling
