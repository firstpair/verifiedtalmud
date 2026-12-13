import VerifiedTalmud.Catalog

namespace Talmud.AbbreviationRule
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 12:5:1–3.
MODELING: Restrict to one enduring written letter satisfying the other conditions and representing one or several letters. Interpret several as at least two. Compare Joshua ben Beteira’s explanation with the Sages’ exemption, independently of writing over previous marks. -/

def counts (p : Person) (represented : Nat) :=
  p = «rabbi-yehoshua-ben-beteira» ∧ 2 ≤ represented

theorem transition (n k : Nat) (positive : n > 0) :
    (¬counts «rabbi-yehoshua-ben-beteira» n ∧ counts «rabbi-yehoshua-ben-beteira» (n+k))
    ↔ n = 1 ∧ 0 < k := by
  simp [counts]
  <;> omega

theorem lostDetail (a b : Nat) (x : a > 0) (y : b > 0) :
    (counts «rabbi-yehoshua-ben-beteira» a ↔ counts «rabbi-yehoshua-ben-beteira» b)
    ↔ ((a = 1) ↔ (b = 1)) := by
  simp [counts]
  <;> omega

theorem information :
    ¬∃ byWritten : Nat → Prop, ∀ represented ≥ 1,
      byWritten 1 ↔ counts «rabbi-yehoshua-ben-beteira» represented := by
  rintro ⟨f,h⟩
  have a := h 1 (by decide)
  have b := h 2 (by decide)
  simp [counts] at a b
  contradiction

end Talmud.AbbreviationRule
