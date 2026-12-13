import VerifiedTalmud.Catalog

namespace Talmud.OnlyToMother
open Catalog
set_option autoImplicit false

def identify (p : Person) (n a b : Prop) := p=«abraham» ∧ (a ∧ (b ↔ ¬n))

theorem unique (n a b : Prop) (h : identify «abraham» n a b) : (a ∧ ¬b) ↔ n := by
  unfold identify at *
  grind

theorem prefixes (a b x y : Prop) (h : identify «abraham» False a b) (k : identify «abraham» True x y) : (a ↔ x) ∧ ¬(b ↔ y) := by
  unfold identify at *
  grind

end Talmud.OnlyToMother
