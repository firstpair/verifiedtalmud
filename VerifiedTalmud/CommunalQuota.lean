import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 71b:9-10. Rabbi Yehoshua distinguishes a quota of communal offerings from the absence of a fixed Paschal quota.
MODEL: Model only whether exhaustion can reveal an extra offering. No inference of liability from this screen alone.
-/
namespace Talmud.CommunalQuota
open Catalog

def test (v : Person) (fixed : Prop) (quota completed : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ fixed ∧ quota≤completed

theorem criterion (f : Prop) (q c k : Nat) :
    ¬test «rabbi-yehoshua-b-hananyah» f q c ∧ test «rabbi-yehoshua-b-hananyah» f q (c+k) ↔ f ∧ c<q ∧ q-c≤k := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (q : Nat) :
    (∃ c, test «rabbi-yehoshua-b-hananyah» f q c) ↔ f := by
  constructor
  · rintro ⟨c,_,x,_⟩
    exact x
  · intro x
    exact ⟨q,rfl,x,by omega⟩

end Talmud.CommunalQuota
