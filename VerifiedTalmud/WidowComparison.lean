import VerifiedTalmud.Catalog

namespace Talmud.WidowComparison
open Catalog

/- SOURCE: Sanhedrin 104a:15.
MODELING: Rav interprets the simile as separation with intended return. Assume an intention to return is attributed to a living spouse. Separate resemblance by absence from literal widowhood. -/

def simile (p : Person) (away : Prop) (returnIntended : Prop) := p=rav ∧ away ∧ returnIntended

def coherent (returnIntended : Prop) (dead : Prop) := returnIntended → ¬dead

theorem nonliteralReading (away : Prop) (returnIntended : Prop) (dead : Prop) : simile rav away returnIntended → coherent returnIntended dead → away ∧ ¬dead := by
  unfold simile coherent at *
  grind

theorem insufficientAbsence (away : Prop) (returnIntended : Prop) (dead : Prop) : away → ¬dead → coherent returnIntended dead ∧ (simile rav away returnIntended ↔ returnIntended) := by
  unfold simile coherent at *
  grind

end Talmud.WidowComparison
