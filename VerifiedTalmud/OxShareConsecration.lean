import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 33a:19-22. Rabbi Yishmael makes the claimant a creditor while Rabbi Akiva gives him a proprietary share.
MODEL: Before judicial transfer test an otherwise valid consecration of a positive amount within the claimant’s share. A mere debt gives no power over the ox itself.
-/
namespace Talmud.OxShareConsecration
open Catalog

def test (v : Person) (s x : Nat) := (v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-akiva») ∧ 0<x ∧ x≤(if v=«rabbi-yishmael-b-elisha» then 0 else s)

theorem criterion (s x : Nat) :
    test «rabbi-akiva» s x ∧ ¬test «rabbi-yishmael-b-elisha» s x ↔ 0<x ∧ x≤s := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (s x y : Nat) (h : test «rabbi-akiva» s x) (q : 0<y) :
    test «rabbi-akiva» s (x+y) ↔ y≤s-x := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.OxShareConsecration
