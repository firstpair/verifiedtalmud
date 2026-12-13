import VerifiedTalmud.Catalog

namespace Talmud.CompletionLanguage
open Catalog
set_option autoImplicit false

def completion (p : Person) (n d : Nat) := p=«rabbi-yonatan» ∧ (n+1=30 ∧ d=30)

theorem plural (n d : Nat) (x : completion «rabbi-yonatan» n d) : n=29 ∧ d-2=28 ∧ 2<n := by
  unfold completion at *
  grind

theorem remaining (n d k : Nat) (x : completion «rabbi-yonatan» n d) (h : k≤n) : d-k=(n-k)+1 ∧ (d-k=1 ↔ k=n) := by
  unfold completion at *
  grind

end Talmud.CompletionLanguage
