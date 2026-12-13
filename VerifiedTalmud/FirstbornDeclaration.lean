import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 13a:6-7. The argument invokes Rabbi’s duty to consecrate a firstborn. The reply distinguishes a duty to declare from status that already obtains.
MODEL: Test dependence on a declaration by comparing outcomes with and without it.
-/
namespace Talmud.FirstbornDeclaration
open Catalog

def test (v : Person) (duty automatic : Prop) := v=«rabi» ∧ duty ∧ ¬automatic

theorem failure (d : Prop) (h : d) :
    ¬test «rabi» d True ∧ test «rabi» d False := by
  simp [test] at * <;> grind

theorem identify (d a : Prop) (h : d) :
    ¬test «rabi» d a ↔ a := by
  simp [test] at * <;> grind

end Talmud.FirstbornDeclaration
