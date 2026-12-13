import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:10:3. Rabbi Jonah questions extending proof about older children to younger ones because a divorce could have intervened.
MODEL: Discrete dates and one possible termination, no remarriage. Test only continuity of marital status.
-/
namespace Talmud.YoungerProof
open Catalog

def test (v : Person) (ending birth : Nat) := v=«rabbi-yonah» ∧ birth<ending

theorem gap (o y : Nat) :
    (∃ t, test «rabbi-yonah» t o ∧ ¬test «rabbi-yonah» t y) ↔ o<y := by
  constructor
  · rintro ⟨t,h⟩; simp [test] at h; omega
  · intro h; exact ⟨y,by simp [test,h]⟩

theorem twoWitnesses (o y : Nat) (h : o<y) :
    ∃ t u, test «rabbi-yonah» t o ∧ test «rabbi-yonah» u o ∧ ¬test «rabbi-yonah» t y ∧ test «rabbi-yonah» u y := by
  exact ⟨y,y+1,by simp [test]; omega⟩

end Talmud.YoungerProof
