import VerifiedTalmud.Catalog

namespace Talmud.FinalService
open Catalog
set_option autoImplicit false

def argument (p : Person) (f c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c → f)

theorem infer (f c : Prop) (x : argument «rabbi-yochanan-b-napacha» f c) (a : c) : f ∧ ¬argument «rabbi-yochanan-b-napacha» (¬f) c := by
  unfold argument at *
  grind

theorem reject (f c : Prop) (x : argument «rabbi-yochanan-b-napacha» f c) (a : ¬f) : ¬c ∧ ¬argument «rabbi-yochanan-b-napacha» f True := by
  unfold argument at *
  grind

end Talmud.FinalService
