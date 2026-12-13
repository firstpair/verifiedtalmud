import VerifiedTalmud.Catalog

namespace Talmud.MovementAndStone
open Catalog

/- SOURCE: Shabbat 83a:4.
MODELING: Rabba locates Rabbi Akiva's innovation in the heavy-stone case, while Rabbi Elazar locates a disagreement in movement. Do not decide the unmentioned stone case under the latter reconstruction. -/

def rabba (p : Person) (movement : Prop) (stone : Prop) := p=«rabbah-b-nachmani» ∧ movement ∧ ¬stone

def akiva (p : Person) (movement : Prop) (stone : Prop) := p=Person.akiva ∧ movement ∧ stone

def elazar (p : Person) (movement : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬movement

theorem firstDisagreement (movement : Prop) (stone : Prop) : rabba «rabbah-b-nachmani» movement stone → ¬elazar «rabbi-elazar-b-pedat» movement := by
  unfold rabba elazar at *
  grind

theorem locatingInnovation (movement : Prop) (stone : Prop) : movement → (rabba «rabbah-b-nachmani» movement stone ↔ ¬akiva Person.akiva movement stone) ∧ ¬elazar «rabbi-elazar-b-pedat» movement := by
  unfold rabba akiva elazar at *
  grind

end Talmud.MovementAndStone
