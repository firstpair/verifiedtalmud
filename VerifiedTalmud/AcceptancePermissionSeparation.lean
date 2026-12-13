import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 26b:12-15. Ravin bar Rav Adda challenges a sunset reading and the reply separates altar acceptance from permission.
MODEL: Model sunset initiation as compatible with acceptance before the majority condition is met. Require a majority for the permission under discussion, without identifying acceptance as sufficient.
-/
namespace Talmud.AcceptancePermissionSeparation
open Catalog

def test (v : Person) (a p : Prop) (x n : Nat) := v=«ravin-b-rav-adda» ∧ (x≤n ∧ (p → a ∧ n<2*x))

theorem criterion (a p : Prop) (x n : Nat) (h : test «ravin-b-rav-adda» a p x n) (q : 2*x≤n) :
    ¬p ∧ test «ravin-b-rav-adda» True False x n := by
  simp [test] at * <;> grind

theorem boundary (a p : Prop) (x n : Nat) (h : test «ravin-b-rav-adda» a p x n) (q : p) :
    ¬test «ravin-b-rav-adda» a p (n-x) n ∧ test «ravin-b-rav-adda» a False (n-x) n := by
  simp [test] at * <;> grind

end Talmud.AcceptancePermissionSeparation
