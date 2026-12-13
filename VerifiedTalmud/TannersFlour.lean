import VerifiedTalmud.Catalog

namespace Talmud.TannersFlour
open Catalog
set_option autoImplicit false

def remove (p : Person) (a : Nat) (h : Prop) := p=«rabbi-natan-habavli» ∧ a<3 ∧ ¬h

theorem boundary (a : Nat) (h : Prop) : (remove «rabbi-natan-habavli» a h ∧ ¬remove «rabbi-natan-habavli» (a+1) h) ↔ a=2 ∧ ¬h := by
  unfold remove at *
  grind

theorem mask (a b : Nat) (x : remove «rabbi-natan-habavli» a False) (y : ¬remove «rabbi-natan-habavli» b False) : a<b ∧ ¬remove «rabbi-natan-habavli» a True ∧ ¬remove «rabbi-natan-habavli» b True := by
  unfold remove at *
  grind

end Talmud.TannersFlour
