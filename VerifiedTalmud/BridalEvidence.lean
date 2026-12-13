import VerifiedTalmud.Catalog
/-! 15b:12. EVIDENCE Compare the original conjunction of signs with the added distribution of roasted grain as a witness to the wedding. -/
namespace Talmud.BridalEvidence
open Catalog

def accepts (p : Person) (veil hair grain : Bool) :=
  (veil = true ∧ hair = true) ∨ (p = «rabbi-yohanan-b-berokah» ∧ grain = true)

theorem added (v h g : Bool) :
    (accepts «rabbi-yohanan-b-berokah» v h g ∧ ¬(v = true ∧ h = true)) ↔
      g = true ∧ (v = false ∨ h = false) := by
  cases v <;> cases h <;> cases g <;> simp [accepts]

theorem grainAlone (g : Bool) : (∀ v h, accepts «rabbi-yohanan-b-berokah» v h g) ↔ g = true := by
  constructor
  · intro t; simpa [accepts] using t false false
  · intro e v h; exact Or.inr ⟨rfl,e⟩

end Talmud.BridalEvidence
