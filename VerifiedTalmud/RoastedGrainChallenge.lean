import VerifiedTalmud.Catalog

namespace Talmud.RoastedGrainChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:8:5.
MODELING: Contrast the suggested restoration explanation of the permissions with Rav's exemption for food edible raw on its own. No exhaustive taxonomy is assumed. -/

def restorable (changed : Prop) (reversible : Prop) := ¬changed ∨ reversible

def rawRoute (p : Person) (rawAlone : Prop) := p=rav ∧ rawAlone

theorem gapInRestoration (changed : Prop) (reversible : Prop) (rawAlone : Prop) : rawRoute rav rawAlone ∧ ¬restorable changed reversible ↔ rawAlone ∧ changed ∧ ¬reversible := by
  unfold restorable rawRoute at *
  grind

theorem whatPermissionDoesNotProve (rawAlone : Prop) : rawRoute rav rawAlone → (restorable True True ∨ rawRoute rav rawAlone) ∧ ¬restorable True False ∧ rawRoute rav rawAlone := by
  unfold restorable rawRoute at *
  grind

end Talmud.RoastedGrainChallenge
