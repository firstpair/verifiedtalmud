import VerifiedTalmud.Catalog

namespace Talmud.RetrospectiveContact
open Catalog
set_option autoImplicit false

def affected (p : Person) (a : Prop) := p=«rav» ∨ a

theorem interval (a : Prop) : (affected «rav» a ∧ ¬affected «shmuel-(amora)» a) ↔ ¬a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold affected at *
  grind

theorem shared (a : Prop) (h : affected «shmuel-(amora)» a) : affected «rav» a ∧ ¬affected «shmuel-(amora)» (¬a) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold affected at *
  grind

end Talmud.RetrospectiveContact
