import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49a:16. Rav Idi's two ordained sons. Compare 49a:13–14 on childlessness as one of several alternatives.
MODEL: A household relation, without deciding which catalog Rav Idi is the father. No inference from ordination to wealth.
-/
namespace Talmud.OrdainedSons
open Catalog

theorem noSingleton (sons : Person → Prop)
    (h : sons «rav-sheshet-b-rav-idi» ∧ sons «rabbi-yehoshua-b-idi») (onlySon : Person) :
    ∃ p, sons p ∧ p ≠ onlySon := by
  by_cases e : onlySon = «rav-sheshet-b-rav-idi»
  · exact ⟨_,h.2,by rw [e]; decide⟩
  exact ⟨_,h.1,Ne.symm e⟩

theorem alternatives (sons : Person → Prop) (widowed divorced : Prop)
    (h : sons «rav-sheshet-b-rav-idi» ∧ sons «rabbi-yehoshua-b-idi») :
    (widowed ∨ divorced ∨ (∀ p, ¬sons p)) ↔ (widowed ∨ divorced) := by
  grind

end Talmud.OrdainedSons
