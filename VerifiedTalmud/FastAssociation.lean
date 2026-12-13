import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 20b:4. Shmuel's prior vow condition (20b:2–3) applies even on the fast of Gedaliah son of Ahikam.
MODEL: contrast the rejected exclusivity condition, holding the wording fixed.
-/
namespace Talmud.FastAssociation
open Catalog

def publicDay (son father : Person) := son = «gedaliah» ∧ father = «ahikam»

def binds (v : Person) (prior : Prop) := v = «shmuel-(amora)» ∧ prior

theorem rejectedTest (prior publicFast : Prop) :
    (binds «shmuel-(amora)» prior ∧ ¬ (prior ∧ ¬ publicFast)) ↔
      prior ∧ publicFast := by
  simp [binds]
  grind

theorem ambiguous (prior : Prop) :
    (prior ∨ publicDay «gedaliah» «ahikam») ∧
    ((prior ∨ publicDay «gedaliah» «ahikam») → binds «shmuel-(amora)» prior) ↔ prior := by
  simp [publicDay,binds]

theorem diagnostic (day : Prop) :
    (∀ prior, (prior ∨ day) → binds «shmuel-(amora)» prior) ↔ ¬ day := by
  simp [binds]
  constructor
  · exact fun h a => h False (.inr a)
  · grind

end Talmud.FastAssociation
