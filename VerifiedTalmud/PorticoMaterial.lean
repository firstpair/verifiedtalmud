import VerifiedTalmud.Catalog
/-! Tamid 28b:3–4. SOURCE: Rav Hisda answers the apparent conflict with
the report of porticoes. MODEL: wood and masonry are the two alternatives.
The question concerns the specified location only. -/
namespace Talmud.PorticoMaterial
open Catalog

inductive Material where | wood | masonry deriving DecidableEq
open Material

def excluded (near : Bool) (m : Material) := near = true ∧ m = wood
def answer (p : Person) (m : Material) := p = «rav-chisda» ∧ m = masonry

theorem resolution (m : Material) : answer «rav-chisda» m ↔ ¬excluded true m := by
  cases m <;> simp [answer,excluded]

theorem site (b : Bool) : excluded b wood ↔ b = true := by simp [excluded]

theorem possible : ∃ m, answer «rav-chisda» m ∧ ¬excluded true m :=
  ⟨masonry,⟨rfl,rfl⟩,(resolution _).mp ⟨rfl,rfl⟩⟩

theorem beyond : ¬excluded false wood ∧ ¬answer «rav-chisda» wood := by
  simp [excluded,answer]

end Talmud.PorticoMaterial
