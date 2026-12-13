import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98b:5. Amemar contrasts full enforceable value with bare paper compensation under the two approaches to indirect damage.
MODEL: Take both valuations in the same units with debt value at least paper value.
-/
namespace Talmud.DocumentDamages
open Catalog

def test (v : Person) (indirect : Bool) (claim paper : Nat) := if v=«amemar» ∧ indirect then claim else paper

theorem difference (c p x : Nat) (h : p≤c) :
    test «amemar» true c p-test «amemar» false c p=x ↔ c=p+x := by
  simp [test] at * <;> omega

theorem pool (a b c d : Nat) (h : b≤a) (k : d≤c) :
    test «amemar» true (a+c) (b+d)=test «amemar» false (a+c) (b+d) ↔ a=b ∧ c=d := by
  simp [test] at * <;> omega

end Talmud.DocumentDamages
