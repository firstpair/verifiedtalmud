import VerifiedTalmud.Catalog
/-! 1:10:1–3. NARRATIVE The two human acts of care. Keep divine care outside the catalog. -/
namespace Talmud.BurialHonors
open Catalog

def tends (p q : Person) := (p = «joseph» ∧ q = «jacob») ∨ (p = «moses» ∧ q = «joseph»)

theorem middle (p q r : Person) :
    (tends p q ∧ tends q r) ↔ p = «moses» ∧ q = «joseph» ∧ r = «jacob» := by
  have a : «jacob» ≠ «joseph» := by decide
  have b : «jacob» ≠ «moses» := by decide
  have c : «joseph» ≠ «moses» := by decide
  unfold tends; grind

theorem indirect : (∃ q, tends «moses» q ∧ tends q «jacob») ∧ ¬ tends «moses» «jacob» := by
  exact ⟨⟨«joseph», (middle _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩, by unfold tends; decide⟩

end Talmud.BurialHonors
