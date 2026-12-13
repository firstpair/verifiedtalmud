import VerifiedTalmud.Catalog
/-! 4:2, the Mishnah in the reader supplement. Model only the status for this rule. Distinguish explicit statements from silence about a woman’s practice. None records a gap in the first formulation. -/
namespace Talmud.PracticeDefault
open Catalog

inductive Evidence | follows | leaves | unknown
open Evidence
def stated : Evidence → Option Bool
  | follows => some false
  | leaves => some true
  | unknown => none
def treated (p : Person) (e : Evidence) := p = «rabbi-yose-b-chalafta» ∧ e ≠ follows
theorem agrees (e : Evidence) (b : Bool) (h : stated e = some b) : treated «rabbi-yose-b-chalafta» e ↔ b = true := by
  cases e <;> cases b <;> simp_all [stated,treated]
theorem gap (e : Evidence) : treated «rabbi-yose-b-chalafta» e ∧ stated e ≠ some true ↔ e = unknown := by
  cases e <;> simp [stated, treated]
theorem extension (f : Evidence → Prop) (known : ∀ e b, stated e = some b → (f e ↔ b = true))
    (d : f unknown) : ∀ e, f e ↔ treated «rabbi-yose-b-chalafta» e := by
  intro e
  cases e with
  | follows => exact (known follows false rfl).trans (agrees _ _ rfl).symm
  | leaves => exact (known leaves true rfl).trans (agrees _ _ rfl).symm
  | unknown => simp [treated,d]

end Talmud.PracticeDefault
