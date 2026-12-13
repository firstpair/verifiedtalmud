import VerifiedTalmud.Catalog

namespace Talmud.LastConsoler
open Catalog
set_option autoImplicit false

def order (p : Person) (t a b c : Nat) := p=«rabbi-akiva» ∧ (t=1 ∧ a=4 ∧ 1<b ∧ b<4 ∧ 1<c ∧ c<4 ∧ b≠c)

theorem middle (t a b c : Nat) (x : order «rabbi-akiva» t a b c) : b+c=5 ∧ (b=2 ↔ c=3) := by
  unfold order at *
  grind

theorem ambiguous (t a b c : Nat) (x : order «rabbi-akiva» t a b c) : order «rabbi-akiva» t a c b ∧ a-t=3 := by
  unfold order at *
  grind

end Talmud.LastConsoler
