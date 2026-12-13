import VerifiedTalmud.Catalog

namespace Talmud.ResidualDoubt
open Catalog

/- SOURCE: Chullin 53a:15–16.
MODELING: Model the scope of the Rav and Samuel dispute only. Separate residual uncertainty from doubt about entry, doubt about the relevant kind, and cases explicitly removed by the shared exceptions. Do not classify unlisted factual scenarios. -/

def concerned (p : Person) (entered kind exceptionCase : Prop) :=
  p = «shmuel-(amora)» ∧ entered ∧ kind ∧ ¬exceptionCase

theorem separate (e k x : Prop) :
    (concerned «shmuel-(amora)» e k x ∧ ¬concerned rav e k x)
      ↔ e ∧ k ∧ ¬x := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  simp [concerned,h]

theorem agreement (e k x : Prop) :
    (concerned «shmuel-(amora)» e k x ↔ concerned rav e k x)
      ↔ ¬e ∨ ¬k ∨ x := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  unfold concerned
  grind

theorem exceptionMatters (e k : Prop) :
    (concerned «shmuel-(amora)» e k False ∧ ¬concerned «shmuel-(amora)» e k True)
      ↔ e ∧ k := by
  simp [concerned]

end Talmud.ResidualDoubt
