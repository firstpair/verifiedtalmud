import VerifiedTalmud.Catalog

namespace Talmud.RefusedImports
open Catalog
set_option autoImplicit false

def caseData (p : Person) (c f : Prop) := p=«ben-atitas» ∧ ¬c ∧ ¬f ∨ p=«nittai-from-tekoa» ∧ c ∧ ¬f

theorem different (c f : Prop) (x : caseData «ben-atitas» c f) : caseData «nittai-from-tekoa» (¬c) f ∧ ¬f := by
  have distinct : «ben-atitas» ≠ «nittai-from-tekoa» := by decide
  unfold caseData at *
  grind

theorem insufficient (c f : Prop) (x : caseData «nittai-from-tekoa» c f) : ¬(c → f) ∧ ¬caseData «ben-atitas» c f := by
  have distinct : «ben-atitas» ≠ «nittai-from-tekoa» := by decide
  unfold caseData at *
  grind

end Talmud.RefusedImports
