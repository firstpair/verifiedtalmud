import VerifiedTalmud.Catalog

namespace Talmud.TempleDonations
open Catalog

/- SOURCE: Arakhin 6a:2–3.
MODELING: Compare Yohanan’s two stages for the gifts in these baraitot. Assume an item is judged at a single offer tick and building completion at that tick counts as the later stage. No policy for other donations is inferred. -/

def accepts (p : Person) (done time : Nat) (defined : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ done ≤ time ∧ ¬defined

theorem crossing (d a b : Nat) (x : Prop) :
    (¬accepts «rabbi-yochanan-b-napacha» d a x ∧ accepts «rabbi-yochanan-b-napacha» d b x)
    ↔ a < d ∧ d ≤ b ∧ ¬x := by
  unfold accepts
  grind

theorem eventual (d : Nat) (x : Prop) :
    (∀ a, ∃ b ≥ a, accepts «rabbi-yochanan-b-napacha» d b x) ↔ ¬x := by
  constructor
  · intro k
    obtain ⟨_,_,h⟩ := k d
    exact h.2.2
  · exact fun h a => ⟨max a d,by omega,rfl,by omega,h⟩

theorem detect (d e : Nat) :
    (∀ t, accepts «rabbi-yochanan-b-napacha» d t False ↔
      accepts «rabbi-yochanan-b-napacha» e t False) ↔ d = e := by
  simp [accepts]
  constructor
  · intro h
    have := h d
    have := h e
    omega
  · grind

end Talmud.TempleDonations
