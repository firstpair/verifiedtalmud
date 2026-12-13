import VerifiedTalmud.Catalog
/-! 120a:2–3. Compare two proposed explanations of Elazar’s reported ruling under the circumstances fixed by the discussion. -/
namespace Talmud.RemarriageEvidence
open Catalog

def permission (p : Person) (testimonyAlone remarried : Bool) :=
  p = «rabbi-elazar-b-pedat» ∧ (testimonyAlone = true ∨ remarried = true)
theorem distinguish (m : Bool) :
    (permission «rabbi-elazar-b-pedat» true m ∧ ¬ permission «rabbi-elazar-b-pedat» false m) ↔ m = false := by cases m <;> simp [permission]
theorem minimal (b : Bool) :
    (permission «rabbi-elazar-b-pedat» b true ∧ ¬ permission «rabbi-elazar-b-pedat» b false) ↔ b = false := by
  cases b <;> simp [permission]

end Talmud.RemarriageEvidence
