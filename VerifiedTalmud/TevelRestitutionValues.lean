import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 84b:9. Rabbi and Rabbi Yose son of Rabbi Judah differ over full untithed value versus only its ordinary component.
MODEL: Write total value as ordinary plus an assessed residual for gifts. This bookkeeping comparison leaves the ensuing proposed explanation open.
-/
namespace Talmud.TevelRestitutionValues
open Catalog

def test (v : Person) (o g p : Nat) := v=«rabi» ∧ p=o+g ∨ v=«rabbi-yose-b-yehudah» ∧ p=o

theorem criterion (o g x y : Nat) (h : test «rabi» o g x) (q : test «rabbi-yose-b-yehudah» o g y) :
    x-y=g ∧ y≤x := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (o g p : Nat) (h : test «rabi» o g p) :
    test «rabbi-yose-b-yehudah» o g p ↔ g=0 := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.TevelRestitutionValues
