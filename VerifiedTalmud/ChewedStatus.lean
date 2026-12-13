import VerifiedTalmud.Catalog

namespace Talmud.ChewedStatus
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:10–11.
MODELING: Compare the initial explanation of Eliezer’s ruling and Nathan’s report of Eliezer. Hold the scope question fixed. Model the two proposed justifications for treating food already in the mouth as consumable without claiming every combination arises. -/

def reason (report : Option Person) (permittedStart chewed : Prop) :=
  (report = none ∧ permittedStart) ∨
  (report = some «rabbi-natan-habavli» ∧ chewed)

theorem divergence (s c : Prop) :
    ¬(reason none s c ↔ reason (some «rabbi-natan-habavli») s c) ↔
    (s ∧ ¬c) ∨ (¬s ∧ c) := by
  unfold reason
  grind

theorem indistinguishable (s c : Prop) :
    (∀ r : Option Person, (r=none ∨ r=some «rabbi-natan-habavli») →
      reason r s c) ↔ s ∧ c := by
  constructor
  · intro h
    have a := h none (Or.inl rfl)
    have b := h _ (Or.inr rfl)
    unfold reason at *
    grind
  · unfold reason
    grind

theorem startAlone :
    ¬∃ f : Prop → Prop, ∀ s c, f s ↔ reason (some «rabbi-natan-habavli») s c := by
  rintro ⟨f,h⟩
  have x := h True False
  have y := h True True
  simp [reason] at x y
  contradiction

end Talmud.ChewedStatus
