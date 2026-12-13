import VerifiedTalmud.Catalog

namespace Talmud.FieldFirewood
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 4:2:3–4.
MODELING: Compare the reported location of disagreement. Outside the disputed cell a report may give agreement or leave the case unspecified. Do not assign missing permissions to the schools. -/

def disputed (speaker : Person) (field scattered : Prop) :=
  scattered ∧ ((speaker = «rabbi-elazar-b-shimon» ∧ field) ∨
    (speaker = «rabbi-natan-habavli» ∧ ¬ field))

theorem location (f s : Prop) :
    (disputed «rabbi-elazar-b-shimon» f s ↔ s ∧ f) ∧
    (disputed «rabbi-natan-habavli» f s ↔ s ∧ ¬ f) := by
  have e : «rabbi-elazar-b-shimon» ≠ «rabbi-natan-habavli» := by decide
  simp [disputed,e,Ne.symm e]

theorem unionOfReports (f s : Prop) :
    disputed «rabbi-elazar-b-shimon» f s ∨ disputed «rabbi-natan-habavli» f s ↔ s := by
  rw [(location f s).1,(location f s).2]
  by_cases h : f <;> simp [h]

theorem exclusive (f s : Prop) :
    ¬ (disputed «rabbi-elazar-b-shimon» f s ∧ disputed «rabbi-natan-habavli» f s) := by
  rw [(location f s).1,(location f s).2]
  exact fun h => h.2.2 h.1.2

end Talmud.FieldFirewood
