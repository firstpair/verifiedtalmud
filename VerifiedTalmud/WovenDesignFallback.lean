import VerifiedTalmud.Catalog

namespace Talmud.WovenDesignFallback
open Catalog
set_option autoImplicit false

def route (p : Person) (r j u b : Prop) := p=«rabbi-yirmeyah» ∧ ((u ↔ r) ∧ (b ↔ ¬r ∧ j))

theorem resolution (r j u b : Prop) (h : route «rabbi-yirmeyah» r j u b) : ((u ∨ b) ↔ r ∨ j) ∧ ¬(u ∧ b) := by
  unfold route at *
  grind

theorem need (r j u v b w : Prop) (h : route «rabbi-yirmeyah» r j u b) (k : route «rabbi-yirmeyah» r False v w) : ((u ∨ b) ∧ ¬(v ∨ w) ↔ ¬r ∧ j) := by
  unfold route at *
  grind

end Talmud.WovenDesignFallback
