import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 150b:5-10. Shmuel appeals to possible access. The objections are answered by distinguishing produce still attached and other independent barriers.
MODEL: Test a counterfactual change to the route alone. Assume the travel obstacle can be removed and keep independent barriers fixed.
-/
namespace Talmud.HypotheticalAccess
open Catalog

def possible (v : Person) (route blocked : Prop) :=
  v=«shmuel-(amora)» ∧ ¬blocked ∧ route

theorem distinction (r b : Prop) :
    ¬possible «shmuel-(amora)» r b ∧ possible «shmuel-(amora)» True b ↔ ¬r ∧ ¬b := by
  simp [possible] <;> grind

theorem invariant (b : Prop) :
    (∀ r, ¬possible «shmuel-(amora)» r b) ↔ b := by
  constructor
  · intro h; simpa [possible] using h True
  · intro h r; simp [possible,h]

end Talmud.HypotheticalAccess
