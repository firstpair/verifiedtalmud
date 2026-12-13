import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 22a:1-2. Rabbi Yohanan invokes majority cancellation despite the firstborn consequence.
MODEL: Hold prior offspring status fixed. Test cancellation for a positive included portion against its surrounding mass by strict majority.
-/
namespace Talmud.FirstbornMassMajority
open Catalog

def test (v : Person) (t s : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<t ∧ t<s)

theorem criterion (t s : Nat) (q : 0<t) :
    test «rabbi-yochanan-b-napacha» t s ↔ 2*t<t+s := by
  simp [test] at * <;> grind

theorem boundary (t s u : Nat) (q : test «rabbi-yochanan-b-napacha» t s) :
    test «rabbi-yochanan-b-napacha» (t+u) s ↔ u<s-t := by
  simp [test] at * <;> grind

end Talmud.FirstbornMassMajority
