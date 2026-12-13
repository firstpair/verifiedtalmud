import VerifiedTalmud.Catalog

namespace Talmud.SpontaneousLiquids
open Catalog
set_option autoImplicit false

def evidence (p : Person) (h a : Prop) := p=«rabbi-elazar-b-pedat» ∧ (h ∧ a)

theorem reject (h a : Prop) (x : evidence «rabbi-elazar-b-pedat» h a) : ¬(a → ¬h) ∧ ¬(h → ¬a) := by
  unfold evidence at *
  grind

theorem incomplete (h : Prop) (x : h) : (∃ a : Prop, evidence «rabbi-elazar-b-pedat» h a) ∧ (∃ a : Prop, h ∧ ¬evidence «rabbi-elazar-b-pedat» h a) := by
  unfold evidence at *
  exact ⟨⟨True, by grind⟩, ⟨False, by grind⟩⟩

end Talmud.SpontaneousLiquids
