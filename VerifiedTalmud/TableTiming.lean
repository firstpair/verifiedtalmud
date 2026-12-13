import VerifiedTalmud.Catalog

namespace Talmud.TableTiming
open Catalog
set_option autoImplicit false

def count (p : Person) (v e : Nat) := p=«rabbi-yonatan» ∧ (v=93 ∧ e=83)

theorem discrepancy (v e : Nat) (h : count «rabbi-yonatan» v e) : e+10=v ∧ v≠e := by
  unfold count at *
  grind

theorem alternative (v e k : Nat) (h : count «rabbi-yonatan» v e) : ((13+14+2+1)+k=v ↔ k=63) ∧ 13+14+2+1<e := by
  unfold count at *
  grind

end Talmud.TableTiming
