import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 30a:5. Rava accepts the possibility that all thirty days of a yearly visit were occupied by business.
MODEL: Test whether testimony to visits alone guarantees a free day. Assume the same maximum of thirty busy days per year.
-/
namespace Talmud.MarketDistraction
open Catalog

def possible (v : Person) (days busy : Nat) :=
  v=«rava» ∧ busy≤days ∧ busy≤30

theorem guarantee (n : Nat) :
    (∀ b, possible «rava» n b → b<n) ↔ 30<n := by
  constructor
  · intro k; by_cases h:n≤30
    · have a:=k n ⟨rfl,Nat.le_refl _,h⟩; omega
    · omega
  · intro k b h; unfold possible at h; omega

theorem repeated (n : Nat) :
    ∃ b : Nat → Nat, ∀ i, i<n → possible «rava» 30 (b i) ∧ 30-b i=0 := by
  exact ⟨fun _ => 30,by simp [possible]⟩

end Talmud.MarketDistraction
