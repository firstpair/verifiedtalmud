import VerifiedTalmud.Catalog

namespace Talmud.RoofThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:4:1–3.
MODELING: Only chamber interiors. Treat a chamber built wholly on one side separately from the Mishnah’s mixed construction. Jacob bar Aḥa supplies the two-opening case. -/

def holy (reader : Person) (built insideDoor outsideDoor : Prop) :=
  reader = «rabbi-yaakov-b-acha» ∧ insideDoor ∧ (outsideDoor → built)

theorem dual (b : Prop) :
    holy «rabbi-yaakov-b-acha» b True True ↔ b := by
  simp [holy]

theorem decisive (i o : Prop) :
    (holy «rabbi-yaakov-b-acha» True i o ∧ ¬ holy «rabbi-yaakov-b-acha» False i o) ↔
    i ∧ o := by
  by_cases h : i <;> simp [holy,h]

theorem noSiteRule :
    ¬ ∃ f : Prop → Prop, ∀ i o : Prop, i ∨ o →
      (f True ↔ holy «rabbi-yaakov-b-acha» True i o) := by
  rintro ⟨f,h⟩
  have k := h True True (Or.inl trivial)
  have e := h False True (Or.inr trivial)
  simp [holy] at k e
  exact e k

end Talmud.RoofThreshold
