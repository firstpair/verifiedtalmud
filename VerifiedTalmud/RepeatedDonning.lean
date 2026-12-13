import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 43a:12-13. Rabbi Judah HaNasi requires a blessing at every donning of tefillin.
MODEL: Compare a once-per-active-day count with the number of discrete donnings across two active days.
-/
namespace Talmud.RepeatedDonning
open Catalog

def test (v : Person) (first second total : Nat) := v=«rabi» ∧ total=first+second

theorem equivalence (a b t : Nat) (h : test «rabi» a b t) (x : 0<a) (y : 0<b) :
    t=2 ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> omega

theorem redistribute (a b t k : Nat) (h : test «rabi» a b t) (x : k≤a) :
    test «rabi» (a-k) (b+k) t := by
  simp [test] at * <;> omega

end Talmud.RepeatedDonning
