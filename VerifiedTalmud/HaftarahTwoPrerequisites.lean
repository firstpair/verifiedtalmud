import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 39b:6. Rabbi Yehoshua ben Levi requires the concluding reader to read Torah first and wait for the scroll to be rolled.
MODEL: Use completion times r and f for the reader’s Torah portion and furling. Model haftarah start h as a later event, without inferring a required duration.
-/
namespace Talmud.HaftarahTwoPrerequisites
open Catalog

def test (v : Person) (r f h : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (r<h ∧ f<h)

theorem criterion (r f h : Nat) :
    test «rabbi-yehoshua-b-levi» r f h ↔ max r f<h := by
  simp [test] <;> omega

theorem boundary (r f h k : Nat) :
    test «rabbi-yehoshua-b-levi» r f (h+k) ↔ max r f + 1-h≤k := by
  simp [test] <;> omega

end Talmud.HaftarahTwoPrerequisites
