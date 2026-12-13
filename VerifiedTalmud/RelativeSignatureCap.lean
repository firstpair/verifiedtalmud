import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 81b:25. Rabbi Yoḥanan allows at most one related supplementary witness because two could be used alongside a qualified witness.
MODEL: Track composition alone, with at least one qualified signer when assessing the danger.
-/
namespace Talmud.RelativeSignatureCap
open Catalog

def test (v : Person) (relatives : Nat) := v=«rabbi-yochanan-b-napacha» ∧ relatives≤1

theorem danger (r q : Nat) (h : 0<q) :
    ¬test «rabbi-yochanan-b-napacha» r ↔ 2≤r ∧ 1≤q := by
  simp [test] at * <;> omega

theorem composition (a b : Nat) (h : test «rabbi-yochanan-b-napacha» a) (k : test «rabbi-yochanan-b-napacha» b) :
    ¬test «rabbi-yochanan-b-napacha» (a+b) ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> omega

end Talmud.RelativeSignatureCap
