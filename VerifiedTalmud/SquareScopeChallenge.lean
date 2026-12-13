import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:3:8. The Hebrew names Rabban Shimon ben Gamliel. The answer restricts the natural-square claim to living beings. English shortens the name.
MODEL: Compare a universal claim with its restricted form. A manufactured square does not count as naturally square.
-/
namespace Talmud.SquareScopeChallenge
open Catalog

def test (v : Person) (restricted living natural square : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (natural ∧ square → restricted ∧ ¬living)

theorem criterion (l n s : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» True l n s ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False l n s ↔ n ∧ s ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (l s : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» True l True s ↔ test «rabban-shimon-b-gamliel-(ii)» True l False s) ↔ ¬(l ∧ s) := by
  simp [test] at * <;> grind

end Talmud.SquareScopeChallenge
