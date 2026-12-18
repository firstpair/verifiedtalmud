import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions

namespace Talmud.DoubleLivelihood
open Catalog
set_option autoImplicit false

def promise (p : Person) (a b : Nat) := p=«rabbi-elazar-hakappar» ∧ (b=a+a)

def reports (speaker source : Person) :=
  speaker = «rav-huna-bar-berekhya» ∧ source = «rabbi-elazar-hakappar»

theorem gain (a b : Nat) (x : promise «rabbi-elazar-hakappar» a b) :
    reports «rav-huna-bar-berekhya» «rabbi-elazar-hakappar» ∧ b-a=a ∧ (a<b ↔ 0<a) := by
  refine ⟨⟨rfl,rfl⟩, ?_⟩
  unfold promise at *
  grind

theorem comparison (a b c d : Nat) (x : promise «rabbi-elazar-hakappar» a b) (h : promise «rabbi-elazar-hakappar» c d) : (b<d ↔ a<c) ∧ b-d=(a-c)+(a-c) := by
  unfold promise at *
  grind

end Talmud.DoubleLivelihood
