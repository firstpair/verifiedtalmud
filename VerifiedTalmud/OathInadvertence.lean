import VerifiedTalmud.Catalog

namespace Talmud.OathInadvertence
open Catalog
set_option autoImplicit false

def oath (p : Person) (v n c : Prop) := p=«abaye» ∧ (n ∨ v ∧ c)

theorem novel (n c : Prop) : (oath «abaye» True n c ∧ ¬ oath «abaye» False n c) ↔ c ∧ ¬n := by
  unfold oath at *
  grind

theorem limit (n c : Prop) (x : oath «abaye» False n c) : oath «abaye» False n (¬c) ∧ oath «abaye» True n c := by
  unfold oath at *
  grind

end Talmud.OathInadvertence
