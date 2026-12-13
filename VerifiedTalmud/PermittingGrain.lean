import VerifiedTalmud.Catalog

namespace Talmud.PermittingGrain
open Catalog

/- SOURCE: Menachot 68b:11–13.
MODELING: Use an ordered time axis with inclusive lower bounds for completed events. Tarfon’s question concerns validity after the fact. Permission in advance remains distinct. -/

def fit (respondent asker : Person) (omer time : Nat) :=
  respondent = «rabbi-yehudah-b-nechemiah» ∧ asker = «rabbi-tarfon» ∧ omer ≤ time

theorem middle (o bread t : Nat) :
    fit «rabbi-yehudah-b-nechemiah» «rabbi-tarfon» o t ∧ ¬ bread ≤ t ↔
    o ≤ t ∧ t < bread := by
  simp [fit]

theorem separates (o b : Nat) :
    (∃ i j, i < b ∧ j < b ∧
      ¬ fit «rabbi-yehudah-b-nechemiah» «rabbi-tarfon» o i ∧
      fit «rabbi-yehudah-b-nechemiah» «rabbi-tarfon» o j) ↔ 0 < o ∧ o < b := by
  simp only [fit,true_and]
  constructor
  · rintro ⟨i,j,k⟩
    omega
  · intro h
    exact ⟨0,o,by omega⟩

theorem boundary (o b : Nat) (before : 0 < o) (later : o < b) :
    ¬ fit «rabbi-yehudah-b-nechemiah» «rabbi-tarfon» o (o-1) ∧
    fit «rabbi-yehudah-b-nechemiah» «rabbi-tarfon» o o ∧ ¬ b ≤ o := by
  simp only [fit,true_and]
  omega

end Talmud.PermittingGrain
