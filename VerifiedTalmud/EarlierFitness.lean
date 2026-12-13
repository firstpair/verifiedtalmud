import VerifiedTalmud.Catalog

namespace Talmud.EarlierFitness
open Catalog
set_option autoImplicit false

def waiting (p : Person) (a j l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∧ (j ↔ a))

theorem timing (a j l : Prop) (x : waiting «rabbi-yochanan-b-napacha» a j l) : (l ∧ ¬j ↔ ¬a) ∧ (j → l) := by
  unfold waiting at *
  grind

theorem onset (a j l : Prop) (x : waiting «rabbi-yochanan-b-napacha» a j l) : waiting «rabbi-yochanan-b-napacha» True l l ∧ (waiting «rabbi-yochanan-b-napacha» True j l ↔ a) := by
  unfold waiting at *
  grind

end Talmud.EarlierFitness
