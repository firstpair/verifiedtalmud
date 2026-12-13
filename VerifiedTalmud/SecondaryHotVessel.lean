import VerifiedTalmud.Catalog
/-! 3:4:4. Formalize Yonah’s explanation that both vessels can remain hot. Restrict permission to the particular distinction discussed. -/
namespace Talmud.SecondaryHotVessel
open Catalog

def hot (p : Person) (_primary : Bool) := p = «rabbi-yonah»
def fence (p : Person) (primary : Bool) := p = «rabbi-yonah» ∧ primary = true
theorem hotPair : hot «rabbi-yonah» true ∧ hot «rabbi-yonah» false ∧ fence «rabbi-yonah» true ∧ ¬ fence «rabbi-yonah» false := by
  simp [hot,fence]
theorem notHeatAlone : ¬ ∃ f : Prop → Prop, ∀ b, f (hot «rabbi-yonah» b) ↔ fence «rabbi-yonah» b := by
  rintro ⟨f,h⟩
  have x := h true
  have y := h false
  simp [hot,fence] at x y
  exact y x

end Talmud.SecondaryHotVessel
