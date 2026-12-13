import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 15a:9. Rabbi Yehuda accepts two writing witnesses with one signing witness, unlike the first opinion. The opposite distribution is accepted.
MODEL: Restrict to the three split groups mentioned. Require one witness for each role, no overlap and at most three agents.
-/
namespace Talmud.SplitAttestation
open Catalog

def accepts (v : Person) (w s : Nat) :=
  0<w ∧ 0<s ∧ w+s≤3 ∧ (s=2 ∨ (v=«rabbi-yehudah-b-ilai» ∧ w=2))
def first (w s : Nat) := w=1 ∧ s=2

theorem total (w s : Nat) :
    accepts «rabbi-yehudah-b-ilai» w s ↔ 0<w ∧ 0<s ∧ w+s=3 := by
  simp [accepts]; omega

theorem swap (w s : Nat) :
    (accepts «rabbi-yehudah-b-ilai» w s ∧ ¬first w s) ↔ first s w := by
  simp [accepts,first]; omega

end Talmud.SplitAttestation
