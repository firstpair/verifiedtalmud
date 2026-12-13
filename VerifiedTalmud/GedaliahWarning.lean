import VerifiedTalmud.Catalog
/-! Niddah 61a:14–16. SOURCE: the Gemara distinguishes a deed from scriptural
imputation. MODEL: vary attention to this one warning, holding the deed fixed.
The conditional measures the stated reason for imputation only. -/
namespace Talmud.GedaliahWarning
open Catalog

def deed (p : Person) := p = «yishmael-ben-netanyah»
def imputed (p adviser : Person) (heeded : Bool) :=
  p = «gedaliah» ∧ adviser = «johanan-b-the-bald» ∧ heeded = false

theorem disjoint (p q : Person) (b : Bool) (h : imputed p q b) : ¬deed p := by
  rw [h.1]
  unfold deed
  decide

theorem warning (q : Person) (b : Bool) :
    imputed «gedaliah» q b ↔ q = «johanan-b-the-bald» ∧ b = false := by simp [imputed]

theorem readings : deed «yishmael-ben-netanyah» ∧ imputed «gedaliah» «johanan-b-the-bald» false ∧ ¬deed «gedaliah» :=
  ⟨rfl, ⟨rfl,rfl,rfl⟩, disjoint _ «johanan-b-the-bald» false ⟨rfl,rfl,rfl⟩⟩

theorem attention : ¬imputed «gedaliah» «johanan-b-the-bald» true ∧ deed «yishmael-ben-netanyah» := by
  simp [imputed, deed]

end Talmud.GedaliahWarning
