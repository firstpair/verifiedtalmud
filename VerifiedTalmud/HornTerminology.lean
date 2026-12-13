import VerifiedTalmud.Catalog

namespace Talmud.HornTerminology
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 3:2:1–2.
MODELING: Test the two proposed lexical conditions on the three discussed examples. Use the explicit baraita on Yose’s bovine ruling. The ibex objection concerns labels in this discussion. Levi’s nonlexical answer is not formalized as a new classification. -/

inductive Kind where | ram | cow | ibex
open Kind
def horn (x : Kind) := x ≠ ibex
def shofar (x : Kind) := x = Kind.ram
def qualifies (p : Person) (x : Kind) := x ≠ cow ∨ p = «rabbi-yose-b-chalafta»
def sages (x : Kind) := x ≠ cow

theorem gap (x : Kind) :
    (qualifies «rabbi-yose-b-chalafta» x ∧ ¬sages x) ↔ x = cow := by
  simp [qualifies,sages]

theorem insufficient :
    ¬ ∃ classify : Prop → Prop, ∀ x, classify (horn x) ↔ sages x := by
  rintro ⟨f,h⟩
  have a := h Kind.ram
  have b := h cow
  simp [horn,sages] at a b
  contradiction

theorem objection (x : Kind) :
    (sages x ∧ ¬horn x ∧ ¬shofar x) ↔ x = ibex := by
  cases x <;> simp [sages,horn,shofar]

theorem simpleRule (x : Kind) :
    (horn x → shofar x) ↔ sages x := by
  cases x <;> simp [horn,shofar,sages]

end Talmud.HornTerminology
