import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 22a:8. Rabbi Akiva treats any blight or mildew and even one wing of the pests as sufficient.
MODEL: Count nonnegative indications in those classes only. Presence tests whether at least one such ground for alarm exists, not how to assess actual risk.
-/
namespace Talmud.MinimalBlightWarning
open Catalog

def test (v : Person) (b m l : Nat) := v=«rabbi-akiva» ∧ (0<b ∨ 0<m ∨ 0<l)

theorem criterion (b m l : Nat) :
    test «rabbi-akiva» b m l ↔ 1≤b+m+l := by
  simp [test] at * <;> grind

theorem boundary (b m l : Nat) (h : test «rabbi-akiva» b m l) :
    ¬test «rabbi-akiva» b m (l-1) ↔ b=0 ∧ m=0 ∧ l=1 := by
  simp [test] at * <;> grind

end Talmud.MinimalBlightWarning
