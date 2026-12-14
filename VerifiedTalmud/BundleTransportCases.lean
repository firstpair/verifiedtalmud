import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 128a:11. Rabban Shimon ben Gamliel contrasts one-hand and two-hand bundles where the first teaching distinguishes preparation as feed.
MODEL: Compare the two stated tests independently for the listed materials. Assume a bundle requiring one or two hands. No general rule for other objects.
-/
namespace Talmud.BundleTransportCases
open Catalog

def test (v : Person) (p : Prop) (h : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((h=1 ∨ h=2) ∧ ((p ∧ h=2) ∨ (¬p ∧ h=1)))

theorem criterion (p : Prop) (h : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» p h) :
    (p ↔ h=2) ∧ (¬p ↔ h=1) := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (h : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» p h) :
    test «rabban-shimon-b-gamliel-(ii)» (¬p) (3-h) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» (¬p) h := by
  simp [test] at * <;> grind

end Talmud.BundleTransportCases
