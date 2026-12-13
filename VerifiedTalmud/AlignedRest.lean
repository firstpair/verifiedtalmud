import VerifiedTalmud.Catalog

namespace Talmud.AlignedRest
open Catalog

/- SOURCE: Niddah 36b:1–2.
MODELING: Historical legal timing comparison only. Assume the preceding case conditions. Use a full interval of d ticks and let wait be the delay until the next start of a night, zero if already aligned. No medical interpretation. -/

def qualifies (p : Person) (d wait duration : Nat) :=
  (p = Person.eliezer ∧ d ≤ duration) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ wait + d ≤ duration)

theorem interval (d w n : Nat) :
    (qualifies Person.eliezer d w n ∧ ¬ qualifies «rabbi-yehoshua-b-hananyah» d w n) ↔
      d ≤ n ∧ n < w+d := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [qualifies,ne,Ne.symm ne]
  <;> omega

theorem equivalence (d w : Nat) :
    (∀ n, qualifies Person.eliezer d w n ↔ qualifies «rabbi-yehoshua-b-hananyah» d w n) ↔
      w = 0 := by
  constructor
  · intro h
    have a := (h d).mp (Or.inl ⟨rfl,Nat.le_refl _⟩)
    have ne : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
    simp [qualifies,ne] at a
    omega
  · rintro rfl n
    simp [qualifies]
    <;> grind

theorem allStarts (d n : Nat) (positive : 0 < d) :
    (∀ w, w < d → qualifies «rabbi-yehoshua-b-hananyah» d w n) ↔ 2*d ≤ n+1 := by
  have ne : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  simp only [qualifies,ne,false_and,false_or,eq_self,true_and]
  constructor
  · intro h
    have a := h (d-1) (by omega)
    omega
  · intro w l
    omega

end Talmud.AlignedRest
