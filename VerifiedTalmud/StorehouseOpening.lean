import VerifiedTalmud.Catalog
/-! 4:3:1,12. LIMIT Consider access to the produce through an existing gap or through a new opening. The latter permission has a location constraint in the report from Shmuel. -/
namespace Talmud.StorehouseOpening
open Catalog

def access (view : Option Person) (source : Person) (existing doorway : Bool) :=
  existing = true ∨ (view = some «rabbi-meir» ∧ source = «shmuel-(amora)» ∧ doorway = true)

theorem added (e d : Bool) :
    (access (some «rabbi-meir») «shmuel-(amora)» e d ∧ ¬access none «shmuel-(amora)» e d) ↔ e = false ∧ d = true := by
  unfold access
  cases e <;> cases d <;> decide

theorem location (d : Bool) :
    (∀ e, access (some «rabbi-meir») «shmuel-(amora)» e d ↔ access none «shmuel-(amora)» e d) ↔ d = false := by
  constructor
  · intro all
    have h := all false
    simpa [access] using h
  · rintro rfl e
    simp [access]

end Talmud.StorehouseOpening
