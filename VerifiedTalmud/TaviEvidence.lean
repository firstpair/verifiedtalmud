import VerifiedTalmud.Catalog

namespace Talmud.TaviEvidence
open Catalog
set_option autoImplicit false

def explained (teacher sleeper : Person) (exempt valid : Prop) :=
  teacher = «rabban-gamliel» ∧ sleeper = «tavi» ∧ (exempt ∨ valid)

theorem observation (v : Prop) : explained «rabban-gamliel» «tavi» True v := by
  simp [explained]

theorem explanatory_force (v : Prop) :
    explained «rabban-gamliel» «tavi» True v ∧
      ¬explained «rabban-gamliel» «tavi» False v ↔ ¬v := by
  simp [explained]

end Talmud.TaviEvidence
