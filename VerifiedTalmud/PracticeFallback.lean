import VerifiedTalmud.Catalog

namespace Talmud.PracticeFallback
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 7:3:2.
MODELING: Abun generalizes Joshua ben Levi’s instruction to consult public practice where a ruling is uncertain and its import unknown. Represent practice as one observed yes or no. A failed trigger means this fallback is silent. -/

def directs (via teacher : Person) (weak known practice decision : Prop) :=
  via = «rabbi-abun-jerusalem» ∧ teacher = «rabbi-yehoshua-b-levi» ∧
  weak ∧ ¬known ∧ (practice ↔ decision)

theorem consistency (w k a b d : Prop)
    (x : directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k a d)
    (y : directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k b d) :
    a ↔ b := by
  unfold directs at *
  grind

theorem possible (w k a b : Prop) :
    (∃ d, directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k a d ∧
     directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k b d) ↔
     w ∧ ¬k ∧ (a ↔ b) := by
  constructor
  · rintro ⟨d,x,y⟩
    have h := consistency w k a b d x y
    unfold directs at x
    grind
  · intro h
    exact ⟨a,by unfold directs; grind⟩

end Talmud.PracticeFallback
