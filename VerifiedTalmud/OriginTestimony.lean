import VerifiedTalmud.Catalog

namespace Talmud.OriginTestimony
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:2:1–3.
MODELING: Model two equally supported conflicting claims about the father dying in possession, with Reuben initially in possession. Compare only the two arrival orders in the passage, assuming both sets ultimately appear. Use the conventional identification of Nahman son of Jacob. -/

def retains (p : Person) (first counter : Nat) :=
  p = «rav-nachman-b-yaakov» ∨ counter = first
def other (first counter : Nat) := counter = first

theorem gap (a b : Nat) (order : a ≤ b) :
    (retains «rav-nachman-b-yaakov» a b ∧ ¬other a b) ↔ a < b := by
  simp [retains,other]
  <;> omega

theorem stable (a b c : Nat) :
    retains «rav-nachman-b-yaakov» a b ↔ retains «rav-nachman-b-yaakov» a c := by
  simp [retains]

theorem evidenceAlone (a : Nat) :
    ¬ ∃ test : Nat → Nat → Prop, ∀ b ≥ a,
      (test 2 2 ↔ (retains «rav-nachman-b-yaakov» a b ↔ other a b)) := by
  rintro ⟨f,h⟩
  have x := h a (Nat.le_refl _)
  have y := h (a+1) (by omega)
  simp [retains,other] at x y
  contradiction

end Talmud.OriginTestimony
