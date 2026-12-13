import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:5:2. Rav Huna and Rabbi Ḥanina extend the protection to prior judicial permission.
MODEL: Compare strict precedence of permission with strict precedence of remarriage on one timeline, excluding simultaneous permission and testimony from the earlier route.
-/
namespace Talmud.PermissionBeforeProof
open Catalog

def test (v : Person) (permission wedding witnesses : Nat) := v=«rav-huna» ∧ permission≤wedding ∧ permission<witnesses

theorem criterion (p w t : Nat) :
    test «rav-huna» p w t ∧ ¬w<t ↔ p<t ∧ t≤w := by
  simp [test] at * <;> grind

theorem boundary (p w t k : Nat) (h : test «rav-huna» p w t) :
    test «rav-huna» (p+k) (w+k) t ↔ k<t-p := by
  simp [test] at * <;> grind

end Talmud.PermissionBeforeProof
