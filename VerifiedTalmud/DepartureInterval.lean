import VerifiedTalmud.Catalog
/-! SOURCE Horayot 4a:4–5. DISPUTE Rava identifies the traveler still in town. MODELING Times mark departure preparations and the actual exit. Compare only the journey factor, holding other conditions fixed. -/
namespace Talmud.DepartureInterval
open Catalog

def liable (reader p : Person) (start exit t : Nat) := reader = «rava» ∧
  ((p = «shimon-b-azzai» ∧ t < exit) ∨ (p = «rabbi-akiva» ∧ t < start))
theorem interval (a e t : Nat) :
    liable «rava» «shimon-b-azzai» a e t ∧ ¬liable «rava» «rabbi-akiva» a e t ↔ a ≤ t ∧ t < e := by
  simp [liable,show «shimon-b-azzai» ≠ «rabbi-akiva» by decide,show «rabbi-akiva» ≠ «shimon-b-azzai» by decide]
  omega
theorem noReverse (a e t : Nat) (order : a ≤ e) (h : liable «rava» «rabbi-akiva» a e t) :
    liable «rava» «shimon-b-azzai» a e t := by
  simp [liable,show «rabbi-akiva» ≠ «shimon-b-azzai» by decide] at h
  exact ⟨rfl,Or.inl ⟨rfl,by omega⟩⟩
theorem earliest (a e : Nat) (h : a < e) :
    liable «rava» «shimon-b-azzai» a e a ∧ ¬liable «rava» «rabbi-akiva» a e a ∧
    ∀ t, t < a → liable «rava» «rabbi-akiva» a e t :=
  ⟨⟨rfl,Or.inl ⟨rfl,h⟩⟩,((interval a e a).mpr ⟨Nat.le_refl _,h⟩).2,
   fun _ lt => ⟨rfl,Or.inr ⟨rfl,lt⟩⟩⟩
theorem noGap (a e : Nat) (h : a ≤ e) :
    (∀ t, liable «rava» «shimon-b-azzai» a e t ↔ liable «rava» «rabbi-akiva» a e t) ↔ a = e := by
  constructor
  · intro eq
    by_cases he : a < e
    · have p := earliest a e he
      exact False.elim (p.2.1 ((eq a).mp p.1))
    · omega
  · rintro rfl t
    simp [liable,show «rabbi-akiva» ≠ «shimon-b-azzai» by decide,show «shimon-b-azzai» ≠ «rabbi-akiva» by decide]

end Talmud.DepartureInterval
