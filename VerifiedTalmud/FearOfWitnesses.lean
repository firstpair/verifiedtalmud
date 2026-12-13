import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28b:8-10. Yoḥanan ben Zakkai blesses his disciples with fear of Heaven at least like fear of people, citing concealment from observers.
MODEL: Interpret the request as a lower bound on concern. Test what follows when a common threshold would deter an act. No claim about actual behavior.
-/
namespace Talmud.FearOfWitnesses
open Catalog

def test (v : Person) (human heaven : Nat) := v=«rabban-yochanan-b-zakkai» ∧ human≤heaven

theorem criterion (h u : Nat) :
    test «rabban-yochanan-b-zakkai» h u ↔ (∀ t, t≤h → t≤u) := by
  constructor
  · intro k t l
    exact Nat.le_trans l k.2
  · intro k
    exact ⟨rfl,k h (Nat.le_refl _)⟩

theorem boundary (h u : Nat) (_h : test «rabban-yochanan-b-zakkai» h u) :
    (∃ t, t≤u ∧ h<t) ↔ h≠u := by
  constructor
  · rintro ⟨t,a,b⟩
    omega
  · intro k
    exact ⟨u,Nat.le_refl _,by simp [test] at * <;> omega⟩

end Talmud.FearOfWitnesses
