import VerifiedTalmud.Catalog

namespace Talmud.JewelryDispatch
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:1:7.
MODELING: Represent Abun’s objection to an inference from the prohibition on sending alone. The bridge from wearing to sending depends on admissible festival use. Permission to handle a utensil for another purpose is separate. -/

def rule (p : Person) (wear use send : Prop) :=
  p = «rabbi-abun-jerusalem» ∧ (wear → use) ∧ (use → send)

theorem noSending (w u : Prop) (h : rule «rabbi-abun-jerusalem» w u False) :
    ¬w ∧ ¬u := by
  unfold rule at h
  grind

theorem bridge (w s : Prop) :
    (∃ u, rule «rabbi-abun-jerusalem» w u s) ↔ (w → s) := by
  constructor
  · rintro ⟨u,h⟩
    unfold rule at h
    grind
  · intro h
    exact ⟨w, by unfold rule; grind⟩

theorem sendingInsufficient :
    ¬∃ f : Prop → Prop, ∀ w u s, rule «rabbi-abun-jerusalem» w u s → (f s ↔ w) := by
  rintro ⟨f,h⟩
  have a := h True True True (by simp [rule])
  have b := h False True True (by simp [rule])
  simp at a b
  contradiction

end Talmud.JewelryDispatch
