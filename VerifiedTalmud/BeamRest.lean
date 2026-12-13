import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 10:2:3. Rabbi Shmuel bar Rav Yitzḥak exempts the beam with an end already in another private domain.
MODEL: Model a beam as consecutive units starting at an offset in a public span. Test completeness of rest only, without claiming sufficiency for liability.
-/
namespace Talmud.BeamRest
open Catalog

def test (v : Person) (start width length : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ width<start+length

theorem overhang (s w n : Nat) (h : s≤w) :
    test «rabbi-shmuel-b-yitzhak» s w n ↔ w-s<n := by
  simp [test] at * <;> omega

theorem shift (s w n k : Nat) (h : k≤s) (_p : test «rabbi-shmuel-b-yitzhak» s w n) :
    ¬test «rabbi-shmuel-b-yitzhak» (s-k) w n ↔ s+n-w≤k := by
  simp [test] at * <;> omega

end Talmud.BeamRest
