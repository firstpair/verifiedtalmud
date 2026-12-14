import VerifiedTalmud.Catalog

namespace Talmud.RoyalTimber
open Catalog
set_option autoImplicit false

def contrast (p : Person) (s t : Nat) (a i c : Prop) := p=«king-solomon» ∧ (s=3 ∧ t=1 ∧ a ∧ i ∧ c)

theorem underdetermined : (∃ a i c : Prop, contrast «king-solomon» 3 1 a i c) ∧ ¬contrast «king-solomon» 3 1 False False False := by
  exact ⟨⟨True,True,True,by simp [contrast]⟩,by simp [contrast]⟩

theorem independent (s t : Nat) (a i c : Prop) (x : contrast «king-solomon» s t a i c) : s=3*t ∧ ¬contrast «king-solomon» s t (¬a) i c ∧ ¬contrast «king-solomon» s t a (¬i) c ∧ ¬contrast «king-solomon» s t a i (¬c) := by
  unfold contrast at *
  grind

end Talmud.RoyalTimber
