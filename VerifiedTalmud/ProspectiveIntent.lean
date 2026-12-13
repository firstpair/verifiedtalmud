import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 9b:25-26. Rabbi Yoḥanan lets intent concerning a later rite affect the current rite. Reish Lakish rejects that disqualification here.
MODEL: Fix a correctly directed first rite and count independent cases with the specified contrary later intent.
-/
namespace Talmud.ProspectiveIntent
open Catalog

def test (v : Person) (ordinary contrary : Nat) := ordinary+(if v=«rabbi-yochanan-b-napacha» then 0 else contrary)

theorem gap (a b : Nat) :
    test «rabbi-shimon-b-lakish» a b-test «rabbi-yochanan-b-napacha» a b=b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem transfer (a b n : Nat) (h : n≤b) :
    test «rabbi-shimon-b-lakish» (a+n) (b-n)=test «rabbi-shimon-b-lakish» a b ∧ test «rabbi-yochanan-b-napacha» (a+n) (b-n)=test «rabbi-yochanan-b-napacha» a b+n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.ProspectiveIntent
