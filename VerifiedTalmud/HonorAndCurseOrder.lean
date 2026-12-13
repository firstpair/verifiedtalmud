import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61a:9-10. Rabbi distinguishes beginning with the greatest for honor and with the least for a curse. Adam comes after Eve and the serpent in the latter example.
MODEL: Assign distinct ranks to the three and take the complete curse order as increasing rank.
-/
namespace Talmud.HonorAndCurseOrder
open Catalog

def test (v : Person) (person : Person) (serpent eveRank human : Nat) := v=«rabi» ∧ person=«adam» ∧ serpent<eveRank ∧ eveRank<human

theorem criterion (s e h : Nat) (_k : test «rabi» «adam» s e h) :
    s+2≤h ∧ ¬test «rabi» «adam» h e s := by
  simp [test,«rabi»,«adam»] at * <;> grind

theorem boundary (s h : Nat) :
    (∃ e, test «rabi» «adam» s e h) ↔ s+2≤h := by
  constructor
  · rintro ⟨e,_,_,k,l⟩
    omega
  · intro k
    exact ⟨s+1,rfl,rfl,by omega⟩

end Talmud.HonorAndCurseOrder
