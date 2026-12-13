import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 33b:13-14. The baraita is said to agree with Rabbi Yehuda on the standing of a bow but disagree about needing full binding.
MODEL: Treat the two commitments independently and compare the proposed partial adoption with full agreement.
-/
namespace Talmud.PartialAdoption
open Catalog

def test (v : Person) (bow requiresFull : Prop) := v=«rabbi-yehudah-b-ilai» ∧ bow ∧ requiresFull

theorem partialCase (b r : Prop) :
    (b ∧ ¬test «rabbi-yehudah-b-ilai» b r) ↔ b ∧ ¬r := by
  simp [test] at * <;> grind

theorem independence (b : Prop) (h : b) :
    test «rabbi-yehudah-b-ilai» b True ∧ ¬test «rabbi-yehudah-b-ilai» b False := by
  simp [test] at * <;> grind

end Talmud.PartialAdoption
