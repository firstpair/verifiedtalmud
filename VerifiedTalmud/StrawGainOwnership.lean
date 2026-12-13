import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 30b:16-19. The Gemara first reads Rabban Shimon ben Gamliel as extending acquisition from enhancement to the underlying straw.
MODEL: Compare the initial reading with the first authority’s gain-only reconstruction. Use additive values p and g with x acquired and y left to the owner. This is not Rav’s later distinction about instruction.
-/
namespace Talmud.StrawGainOwnership
open Catalog

def test (v : Person) (u : Prop) (p g x y : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (x+y=p+g ∧ ((u ∧ y=0) ∨ (¬u ∧ x=g)))

theorem criterion (p g x y : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» True p g x y ∧ test «rabban-shimon-b-gamliel-(ii)» False p g x y ↔ p=0 ∧ x=g ∧ y=0 := by
  simp [test] at * <;> grind

theorem boundary (p g x y : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» False p g x y) :
    test «rabban-shimon-b-gamliel-(ii)» True p g (x+y) 0 ∧ y=p := by
  simp [test] at * <;> grind

end Talmud.StrawGainOwnership
