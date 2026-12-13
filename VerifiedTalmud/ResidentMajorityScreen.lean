import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3a:12. Rav Asi’s teaching counts residents of the Land for the majority.
MODEL: Avoid choosing between namesakes. Compare resident participants and nonparticipants before adding outsiders on either side.
-/
namespace Talmud.ResidentMajorityScreen
open Catalog

def test (p n : Nat) := n<p

theorem criterion (p n a b : Nat) (h : test p n) :
    ¬test (p+a) (n+b) ↔ p-n+a≤b := by
  simp [test] at * <;> grind

theorem boundary (p n k : Nat) :
    test (p+k) (n+k) ↔ test p n := by
  simp [test] at * <;> grind

end Talmud.ResidentMajorityScreen
