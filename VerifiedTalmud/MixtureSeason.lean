import VerifiedTalmud.Catalog

namespace Talmud.MixtureSeason
open Catalog
set_option autoImplicit false

def barred (p : Person) (t : Prop) (n : Nat) := p=«rava» ∧ (t ∧ 0<n)

theorem season (n : Nat) : (barred «rava» True n ∧ ¬ barred «rava» False n) ↔ 0<n := by
  unfold barred at *
  grind

theorem pool (a b : Nat) (t : Prop) : barred «rava» t (a+b) ↔ barred «rava» t a ∨ barred «rava» t b := by
  unfold barred at *
  grind

end Talmud.MixtureSeason
