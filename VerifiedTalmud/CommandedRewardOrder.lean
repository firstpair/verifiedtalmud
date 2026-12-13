import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 3a:3. Rabbi Ḥanina ranks commanded performance above voluntary performance. The passage rejects the inference to no reward at all.
MODEL: Use a positive ordinal rank for voluntary performance as the passage’s separate premise. Test what the ordering by itself can establish.
-/
namespace Talmud.CommandedRewardOrder
open Catalog

def test (v : Person) (commanded voluntary : Nat) (positive : Prop) := v=«rabbi-chanina-b-chama» ∧ voluntary<commanded ∧ (positive → 0<voluntary)

theorem criterion (c : Nat) :
    test «rabbi-chanina-b-chama» c 0 False ∧ ¬test «rabbi-chanina-b-chama» c 0 True ↔ 0<c := by
  simp [test] at * <;> grind

theorem boundary (c : Nat) :
    (∃ v, test «rabbi-chanina-b-chama» c v True) ↔ 2≤c := by
  constructor
  · rintro ⟨v,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨1,by simp [test] <;> omega⟩

end Talmud.CommandedRewardOrder
