import VerifiedTalmud.Catalog

namespace Talmud.StudyOffering
open Catalog
set_option autoImplicit false

def credit (p : Person) (s c o : Prop) := p=«rabbi-yonatan» ∧ ((s → c) ∧ ¬o)

theorem figurative (s c o : Prop) (h : credit «rabbi-yonatan» s c o) (x : s) : c ∧ ¬(c → o) := by
  unfold credit at *
  grind

theorem absence : credit «rabbi-yonatan» False True False ∧ credit «rabbi-yonatan» False False False ∧ ¬credit «rabbi-yonatan» True False False := by
  unfold credit at *
  grind

end Talmud.StudyOffering
