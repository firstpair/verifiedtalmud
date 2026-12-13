import VerifiedTalmud.Catalog

namespace Talmud.PaternalVowLimit
open Catalog
set_option autoImplicit false

def limit (p : Person) (h v a : Prop) := p=«rabbi-meir» ∧ ((a ↔ h ∧ ¬v))

theorem shared (v a : Prop) (x : limit «rabbi-meir» True v a) : (¬a ↔ v) ∧ ¬(a ∧ v) := by
  unfold limit at *
  grind

theorem diverge (v a b : Prop) (x : limit «rabbi-meir» True v a) (y : limit «rabbi-meir» False v b) : (a ∧ ¬b) ↔ ¬v := by
  unfold limit at *
  grind

end Talmud.PaternalVowLimit
