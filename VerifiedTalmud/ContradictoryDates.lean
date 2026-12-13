import VerifiedTalmud.Catalog

namespace Talmud.ContradictoryDates
open Catalog

/- SOURCE: Ketubot 22b:2–3.
MODELING: Only the competing responses after remarriage with two conflicting pairs. Assume the later discussion’s prerequisites concerning knowledge. The reported orderings are strict. No adjudication of simultaneous testimony. -/

def leave (reader : Person) (testimony wedding : Nat) :=
  reader = «rabbi-menahem-b-r-yose» ∧ testimony < wedding

theorem stable (t w delay : Nat) :
    leave «rabbi-menahem-b-r-yose» (t+delay) (w+delay) ↔
    leave «rabbi-menahem-b-r-yose» t w := by
  simp [leave]

theorem shift (t w d : Nat) :
    leave «rabbi-menahem-b-r-yose» t w ∧ w < t+d ↔
    t < w ∧ w-t < d := by
  simp only [leave,true_and]
  omega

theorem observations :
    ¬ ∃ rule : Nat → Nat → Prop, ∀ t w, t ≠ w →
      (rule 2 2 ↔ leave «rabbi-menahem-b-r-yose» t w) := by
  rintro ⟨rule,h⟩
  have a := h 0 1 (by decide)
  have b := h 1 0 (by decide)
  simp [leave] at a b
  exact b a

def assurance (authority : Person) (witness certain : Prop) :=
  authority = «rav-sheshet» ∧ witness ∧ certain

theorem knowledge (a b : Prop) :
    (a ∨ b) ∧ ¬ assurance «rav-sheshet» a b ↔ (a ∧ ¬ b) ∨ (b ∧ ¬ a) := by
  by_cases h : a <;> by_cases k : b <;> simp [assurance,h,k]

end Talmud.ContradictoryDates
