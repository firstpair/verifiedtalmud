import VerifiedTalmud.Catalog

namespace Talmud.ReadingObjections
open Catalog

/- SOURCE: Megillah 20a:4–6.
MODELING: Use the two grounds explicitly invoked against the childhood reports. Mark the second objection by the observed authority’s prior permission. Passing these objections by itself does not establish a valid proof. -/

def survives (authority : Person) (adult : Prop) :=
  adult ∧ authority ≠ «rabbi-yehudah-b-ilai»
def hearing (witness : Person) :=
  if witness = rabi then «rabbi-yehudah-b-ilai» else «rabbi-tarfon»

theorem distinction (adult : Prop) :
    (survives (hearing «rabbi-yehudah-b-ilai») adult ∧
      ¬survives (hearing rabi) adult) ↔ adult := by
  have h : «rabbi-yehudah-b-ilai» ≠ rabi := by decide
  have k : «rabbi-tarfon» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [survives,hearing,h,k]

theorem secondObjection :
    ¬∃ adult, survives (hearing rabi) adult := by
  simp [survives,hearing]

theorem ageOnly :
    ¬∃ test : Prop → Prop, ∀ adult,
      (test adult ↔ survives (hearing «rabbi-yehudah-b-ilai») adult) ∧
      (test adult ↔ survives (hearing rabi) adult) := by
  rintro ⟨f,h⟩
  have := (h True).1.symm.trans (h True).2
  have a := (distinction True).mpr trivial
  exact a.2 (this.mp a.1)

end Talmud.ReadingObjections
