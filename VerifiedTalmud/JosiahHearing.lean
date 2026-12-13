import VerifiedTalmud.Catalog

namespace Talmud.JosiahHearing
open Catalog
set_option autoImplicit false

def credited (reader listener : Person) (h r a : Prop) := reader=«shafan» ∧ listener=«josiah» ∧ h ∧ (r ∨ h ∧ a)

theorem objection (a : Prop) : credited «shafan» «josiah» True True a ∧ (credited «shafan» «josiah» True False a ↔ a) := by
  have distinct : «shafan» ≠ «josiah» := by decide
  unfold credited at *
  grind

theorem answer (h r a : Prop) (x : credited «shafan» «josiah» h r a) (y : ¬r) : h ∧ a ∧ ¬credited «shafan» «josiah» h r (¬a) := by
  have distinct : «shafan» ≠ «josiah» := by decide
  unfold credited at *
  grind

end Talmud.JosiahHearing
