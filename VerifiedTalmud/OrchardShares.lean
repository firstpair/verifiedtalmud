import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 37a:3. Rav Zevid gives the ground to its possessor. Rav Pappa assigns half to the tree holder.
MODEL: Compare values in units of half the land value, treating the trees separately.
-/
namespace Talmud.OrchardShares
open Catalog

def test (v : Person) (tree half : Nat) := tree + if v=«rav-pappa» then half else 0

theorem balance (t h : Nat) :
    test «rav-zevid» t h+2*h=test «rav-pappa» t h+h ∧ (test «rav-pappa» t h≥h) := by
  simp [test,«rav-zevid»,«rav-pappa»] at * <;> omega

theorem ranking (t h : Nat) :
    test «rav-zevid» t h<2*h ∧ h<test «rav-pappa» t h ↔ 0<t ∧ t<2*h := by
  simp [test,«rav-zevid»,«rav-pappa»] at * <;> omega

end Talmud.OrchardShares
