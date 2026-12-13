import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 64a:14. Rabbi Yehuda reports that the third group never reached Ahavti. Repetitions require finishing Hallel.
MODEL: Use ordered cumulative positions with the marker within the first recital and positive recital length.
-/
namespace Talmud.ThirdGroupSong
open Catalog

def test (v : Person) (progress marker : Nat) := v=«rabbi-yehudah-b-ilai» ∧ progress<marker

theorem unfinished (p m l : Nat) (h : test «rabbi-yehudah-b-ilai» p m) (k : m≤l) :
    p<l ∧ p<2*l := by
  simp [test] at * <;> omega

theorem converse (m l : Nat) (h : m≤l) :
    (∀ p, p<l → test «rabbi-yehudah-b-ilai» p m) ↔ m=l := by
  constructor
  · intro s; by_cases e : m<l; · have q:=s m e; simp [test] at q
    omega
  · intro e p k; simp [test]; omega

end Talmud.ThirdGroupSong
