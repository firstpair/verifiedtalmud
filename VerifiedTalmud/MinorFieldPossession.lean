import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 112b:2-3. Rabbi Abbahu’s precedent for immediate removal is challenged by the father’s established possession.
MODEL: Compare extending removal unconditionally with limiting it where inherited possession does not support the minor. Hold the unresolved claim fixed.
-/
namespace Talmud.MinorFieldPossession
open Catalog

def test (v : Person) (r f m : Prop) := v=«rabbi-abahu» ∧ (m ∧ (r → ¬f))

theorem criterion (f m : Prop) :
    test «rabbi-abahu» False f m ∧ ¬test «rabbi-abahu» True f m ↔ f ∧ m := by
  simp [test] at * <;> grind

theorem boundary (r m : Prop) :
    test «rabbi-abahu» r False m ∧ ¬test «rabbi-abahu» r True m ↔ r ∧ m := by
  simp [test] at * <;> grind

end Talmud.MinorFieldPossession
