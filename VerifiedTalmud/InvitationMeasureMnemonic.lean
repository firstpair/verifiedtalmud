import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 3:8:4. Rabbi Yudan cites the invitation measures as a mnemonic and Rabbi Yehuda’s measure there is an egg.
MODEL: Use symbolic olive and egg volumes on one scale. Compare invitation thresholds alone without resolving the reversed textual tradition.
-/
namespace Talmud.InvitationMeasureMnemonic
open Catalog

def test (v : Person) (o e x : Nat) := v=«rabbi-yudan» ∧ o≤x ∨ v=«rabbi-yehudah-b-ilai» ∧ e≤x

theorem criterion (o e x : Nat) :
    test «rabbi-yudan» o e x ∧ ¬test «rabbi-yehudah-b-ilai» o e x ↔ o≤x ∧ x<e := by
  simp [test,«rabbi-yudan»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (o e x k : Nat) (h : test «rabbi-yudan» o e x) (_q : ¬test «rabbi-yehudah-b-ilai» o e x) :
    test «rabbi-yehudah-b-ilai» o e (x+k) ↔ x-o+k≥e-o := by
  simp [test,«rabbi-yudan»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.InvitationMeasureMnemonic
