import VerifiedTalmud.Catalog

namespace Talmud.AdultVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:2:1–5.
MODELING: Elazar’s adult betrothal reading. Distinguish an independent power in adulthood from acquisition of the father’s power by his death. Test reliance on either of these two grounds only. -/

def ground (p : Person) (adult : Prop) (betrothed : Prop) (inherited : Prop) := p=«rabbi-elazar-b-pedat» ∧ (adult ∧ betrothed ∧ ¬inherited)

theorem criterion (adult : Prop) (betrothed : Prop)  : (∃ i, ground «rabbi-elazar-b-pedat» adult betrothed i) ↔ adult ∧ betrothed := by
  constructor
  · rintro ⟨i, h⟩; exact ⟨h.2.1,h.2.2.1⟩
  · intro h; exact ⟨False,rfl,h.1,h.2,by simp⟩

theorem consequence (adult : Prop) (betrothed : Prop) (inherited : Prop) : ground «rabbi-elazar-b-pedat» adult betrothed False ∧ ¬ground «rabbi-elazar-b-pedat» adult betrothed inherited ↔ adult ∧ betrothed ∧ inherited := by
  unfold ground at *
  grind

end Talmud.AdultVows
