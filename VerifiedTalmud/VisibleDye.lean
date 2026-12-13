import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Orlah 3:1:15–16. DISPUTE Compare the two answers for a sherd. MODELING Zeira’s restriction on the visible cloth is imposed separately. -/
namespace Talmud.VisibleDye
open Catalog

def position (p : Person) (sherd : Prop) :=
  (p = «rabbi-elazar-b-pedat» ∧ ¬sherd) ∨ (p = «rabbi-yochanan-b-napacha» ∧ sherd)
def distinction (p : Person) (_sherd cloth : Prop) := p = «rav-zera» ∧ ¬cloth
theorem permissive (s c : Prop) :
    position «rabbi-yochanan-b-napacha» s ∧ distinction «rav-zera» s c ↔ s ∧ ¬ c := by
  simp [position,distinction,show «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» by decide]
theorem sameAnswer (p : Person) (s c : Prop) (h : position p s)
    (d : distinction «rav-zera» s c) : (s ↔ c) ↔ p = «rabbi-elazar-b-pedat» := by
  have n := d.2
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp [n,h]
  · simp [n,h, show «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» by decide]
theorem failedTransfer : ∃ s c : Prop, position «rabbi-yochanan-b-napacha» s ∧ distinction «rav-zera» s c ∧ ¬ (s → c) :=
  ⟨True,False,Or.inr ⟨rfl,trivial⟩,⟨rfl,id⟩,fun h => h trivial⟩

end Talmud.VisibleDye
