import VerifiedTalmud.Catalog

namespace Talmud.SuspendedName
open Catalog

/- SOURCE: Menachot 30b:2–3.
MODELING: For a planned suspension with at least one letter above the line, compare Rabbi Shimon Shezuri's whole-name allowance with the refusal reported in Rabbi Meir's name. Present counts letters left on the line. -/

def layout (letters : Nat) (suspended : Nat) (present : Nat) := letters=suspended+present ∧ 0<suspended

def whole (p : Person) (letters : Nat) (suspended : Nat) := p=«rabbi-shimon-shezuri» ∧ suspended=letters

def refusal (p : Person) (suspended : Nat) := p=«rabbi-meir» ∧ 0<suspended

theorem partialSuspension (letters : Nat) (suspended : Nat) (present : Nat) : layout letters suspended present → (¬whole «rabbi-shimon-shezuri» letters suspended ↔ 0<present) := by
  unfold layout whole at *
  grind

theorem preciseConflict (letters : Nat) (suspended : Nat) (present : Nat) : layout letters suspended present → (whole «rabbi-shimon-shezuri» letters suspended ∧ refusal «rabbi-meir» suspended ↔ present=0 ∧ suspended=letters) := by
  unfold layout whole refusal at *
  grind

end Talmud.SuspendedName
