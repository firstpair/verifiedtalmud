import VerifiedTalmud.Catalog

namespace Talmud.AttributedTeaching
open Catalog
set_option autoImplicit false

def tradition (p : Person) (r a n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r ∧ a → n))

theorem converse (r a : Prop) (h : tradition «rabbi-yochanan-b-napacha» r a False) (x : r) : ¬a ∧ tradition «rabbi-yochanan-b-napacha» r a True := by
  unfold tradition at *
  grind

theorem omission (r n : Prop) (h : tradition «rabbi-yochanan-b-napacha» r True n) (x : ¬n) : ¬r ∧ tradition «rabbi-yochanan-b-napacha» True False n := by
  unfold tradition at *
  grind

end Talmud.AttributedTeaching
