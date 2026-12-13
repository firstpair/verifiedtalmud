import VerifiedTalmud.Catalog

namespace Talmud.UnboundedBooks
open Catalog
set_option autoImplicit false

def unbounded (p : Person) (d : Nat → Prop) := p=«rava» ∧ (∀ n, ∃ k, d k ∧ n<k)

theorem joint (d : Nat → Prop) (a b : Nat) (x : unbounded «rava» d) : ∃ k, d k ∧ a<k ∧ b<k := by
  obtain ⟨k,h,g⟩ := x.2 (a+b)
  exact ⟨k,h,by omega,by omega⟩

theorem extend (d : Nat → Prop) (a b : Nat) (x : unbounded «rava» d) : ∃ k, d k ∧ a<k ∧ k-a>b := by
  obtain ⟨k,h,g⟩ := x.2 (a+b)
  exact ⟨k,h,by omega,by omega⟩

end Talmud.UnboundedBooks
