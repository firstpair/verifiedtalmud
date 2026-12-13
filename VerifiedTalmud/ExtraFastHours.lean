import VerifiedTalmud.Catalog

namespace Talmud.ExtraFastHours
open Catalog

/- SOURCE: Taanit 11b:4–6.
MODELING: Rav Yosef offers two possibilities. Model the negative prayer observation under either of his alternatives and under Abaye’s interpretation of Rav Huna. Treat advance acceptance separately from the duration. -/

def predicts (p : Person) (recognized prayer accepted : Prop) :=
  recognized ∧ prayer ∧ (p = abaye → accepted)
def hours (p : Person) (recognized prayer : Prop) :=
  p = abaye ∧ recognized ∧ prayer

theorem application (r k a : Prop) (h : hours abaye r k) :
    predicts abaye r k a ↔ a := by
  unfold predicts
  unfold hours at h
  grind

theorem possible (a : Prop) :
    (∃ r k, hours abaye r k ∧ ¬predicts abaye r k a) ↔ ¬a := by
  constructor
  · rintro ⟨r,k,h,n⟩
    exact fun x => n ((application _ _ _ h).mpr x)
  · exact fun h => ⟨True,True,⟨rfl,trivial,trivial⟩,fun k => h (k.2.2 rfl)⟩

theorem omissionAlone :
    ¬(∀ r k a : Prop, ¬predicts abaye r k a → (¬r ∨ ¬k)) := by
  intro h
  have := h True True False
  simp [predicts] at this

end Talmud.ExtraFastHours
