import VerifiedTalmud.Catalog

namespace Talmud.DesignatedStructure
open Catalog

/- SOURCE: Berakhot 26a:3–5.
MODELING: Hisda's reported permission is narrowed to prayer opposite a new facility. Test both possible effects of designation on praying inside. Keep Ravina's question open. -/

def provisional (empty : Prop) (inside : Prop) := empty ∧ ¬inside

def resolved (p : Person) (newRoom : Prop) (inside : Prop) := p=«rav-chisda» ∧ newRoom ∧ ¬inside

def hypothesis (newRoom : Prop) (inside : Prop) (designation : Prop) := newRoom ∧ (inside → ¬designation)

theorem whatEmptinessMisses (newRoom : Prop) (empty : Prop) (inside : Prop) : (newRoom → empty) → (provisional empty inside ∧ ¬resolved «rav-chisda» newRoom inside ↔ empty ∧ ¬newRoom ∧ ¬inside) := by
  unfold provisional resolved at *
  grind

theorem robustPermission (newRoom : Prop) (inside : Prop) : resolved «rav-chisda» newRoom inside ↔ hypothesis newRoom inside True ∧ hypothesis newRoom inside False := by
  unfold resolved hypothesis at *
  grind

end Talmud.DesignatedStructure
