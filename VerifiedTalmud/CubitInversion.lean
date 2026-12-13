import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 5b:11. Rabbi Meir uses six handbreadths throughout. Rabbi Yehuda uses five for vessels and six for structures.
MODEL: Compare additive integral runs of cubits. No inference about deriving the height rule.
-/
namespace Talmud.CubitInversion
open Catalog

def test (v : Person) (building vessels : Nat) := 6*building+(if v=«rabbi-meir» then 6 else 5)*vessels

theorem decoding (b v : Nat) :
    test «rabbi-meir» b v-test «rabbi-yehudah-b-ilai» b v=v ∧ test «rabbi-meir» b v/6-v=b := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem possible (a b : Nat) :
    (∃ x y, test «rabbi-meir» x y=a ∧ test «rabbi-yehudah-b-ilai» x y=b) ↔ a%6=0 ∧ b≤a ∧ 5*a≤6*b := by
  constructor
  · rintro ⟨x,y,h,k⟩; simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at h k; omega
  · intro h; exact ⟨a/6-(a-b),a-b,by simp [test]; omega,by simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega⟩

end Talmud.CubitInversion
