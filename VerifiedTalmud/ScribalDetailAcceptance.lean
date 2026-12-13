import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:4. Rabbi Yose son of Rabbi Yehuda includes even a scribal detail among exclusions defeating acceptance.
MODEL: Count explicit reservations on primary matters and on scribal details separately. Compare with a primary-only test without attributing the latter to the other speaker.
-/
namespace Talmud.ScribalDetailAcceptance
open Catalog

def test (v : Person) (p s : Nat) := v=«rabbi-yose-b-yehudah» ∧ (p+s=0)

theorem criterion (p s : Nat) :
    (p=0 ∧ ¬test «rabbi-yose-b-yehudah» p s) ↔ p=0 ∧ 0<s := by
  simp [test] at * <;> grind

theorem boundary (p s x y : Nat) (h : x≤p) (q : y≤s) :
    test «rabbi-yose-b-yehudah» (p-x) (s-y) ↔ x+y=p+s := by
  simp [test] at * <;> grind

end Talmud.ScribalDetailAcceptance
