import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 7a:20. Rabbi Shimon’s quoted exception requires the head and most of the body to resemble the mother.
MODEL: Test the reported exception alone in the cow case. Use equal body units and a strict majority.
-/
namespace Talmud.MaternalResemblance
open Catalog

def test (v : Person) (head : Prop) (similar other : Nat) := v=«shimon-bar-yochai» ∧ head ∧ other<similar

theorem edge (h : Prop) (a b : Nat) :
    (test «shimon-bar-yochai» h (a+1) b ∧ ¬test «shimon-bar-yochai» h a b) ↔ h ∧ a=b := by
  simp [test] at * <;> grind

theorem replace (h : Prop) (a b k : Nat) (p : k≤a) :
    test «shimon-bar-yochai» h (a-k) (b+k) ↔ h ∧ b+2*k<a := by
  simp [test] at * <;> grind

end Talmud.MaternalResemblance
