import VerifiedTalmud.Catalog

namespace Talmud.OilBeforeSalt
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:2:1.
MODELING: Model Yose’s oil-first distinction only. Each flag records adding oil to one component before water and salt meet. The strong or mild distinction is left uninterpreted because the Hebrew may instead refer to quantity. -/

def qualifies (p : Person) (water salt : Prop) :=
  p=«rabbi-yose-b-chalafta» ∧ (water ∨ salt)

theorem symmetric (w s : Prop) :
    qualifies «rabbi-yose-b-chalafta» w s ↔ qualifies «rabbi-yose-b-chalafta» s w := by
  unfold qualifies
  grind

theorem necessary (s : Prop) :
    (∀ w, qualifies «rabbi-yose-b-chalafta» w s) ↔ s := by
  constructor
  · intro h
    simpa [qualifies] using h False
  · unfold qualifies
    grind

theorem amountOnly :
    ¬∃ f : Nat → Prop, ∀ n w s, f n ↔ qualifies «rabbi-yose-b-chalafta» w s := by
  rintro ⟨f,h⟩
  have x := h 1 True False
  have y := h 1 False False
  simp [qualifies] at x y
  contradiction

end Talmud.OilBeforeSalt
