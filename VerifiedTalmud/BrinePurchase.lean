import VerifiedTalmud.Catalog

namespace Talmud.BrinePurchase
open Catalog
set_option autoImplicit false

def mixture (p : Person) (b o : Nat) := p=«rabbi-elazar-b-pedat» ∧ (0<b ∧ 0<o)

theorem purchase (b o : Nat) (x : mixture «rabbi-elazar-b-pedat» b o) : b+o>o ∧ b+o>b := by
  unfold mixture at *
  grind

theorem proportion (b o : Nat) (x : mixture «rabbi-elazar-b-pedat» b o) : ∃ m, o<m ∧ m≤b+o ∧ (∀ n, o<n → m≤n) := by
  unfold mixture at x
  refine ⟨o+1, ?_, ?_, ?_⟩ <;> omega

end Talmud.BrinePurchase
