import VerifiedTalmud.Catalog

namespace Talmud.SanctityLabels
open Catalog

/- SOURCE: Sanhedrin 53b:1–4.
MODELING: Use the two class names in the opening comparison. True denotes the priestly class on input and the sanctity label on output. Judah exchanges the terms. Model the challenge about halitzah only as a conditional incompatibility at this step. -/

def sanctity (speaker : Option Person) (priest : Prop) :=
  (speaker=none ∧ priest) ∨ (speaker=some «rabbi-yehudah-b-ilai» ∧ ¬priest)
def consequence (p : Person) (required : Prop) :=
  (p=«rabbi-yehudah-b-ilai» ∧ required) ∨ (p=Person.akiva ∧ ¬required)

theorem reversal (x : Prop) :
    sanctity (some «rabbi-yehudah-b-ilai») x ↔ ¬sanctity none x := by
  simp [sanctity]

theorem samePartition (x y : Prop) :
    (sanctity (some «rabbi-yehudah-b-ilai») x ↔ sanctity (some «rabbi-yehudah-b-ilai») y) ↔
    (sanctity none x ↔ sanctity none y) := by
  rw [reversal,reversal]
  grind

theorem objection (r : Prop) :
    ¬(consequence «rabbi-yehudah-b-ilai» r ∧ consequence Person.akiva r) := by
  have ne : Person.akiva ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold consequence
  grind

end Talmud.SanctityLabels
