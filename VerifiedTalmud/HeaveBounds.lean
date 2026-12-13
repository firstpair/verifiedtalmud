import VerifiedTalmud.Catalog

namespace Talmud.HeaveBounds
open Catalog

/- SOURCE: Jerusalem Terumot 4:4:1,8.
MODELING: Use positive integral portions, test only the initial upper
limit, and require a positive crop. Read Ishmael’s half as a ceiling.
The separate question of how to treat excess is outside these tests. -/

def within (sage : Person) (total q : Nat) :=
  0 < q ∧ ((sage = Person.eliezer ∧ 10*q ≤ total) ∨
    (sage = «rabbi-yishmael-b-elisha» ∧ 2*q ≤ total) ∨
    ((sage = «rabbi-tarfon» ∨ sage = Person.akiva) ∧ q < total))

theorem chain (n q : Nat) :
    (within Person.eliezer n q → within «rabbi-yishmael-b-elisha» n q) ∧
    (within «rabbi-yishmael-b-elisha» n q → within Person.akiva n q) ∧
    (within Person.akiva n q ↔ within «rabbi-tarfon» n q) := by
  simp [within,Person.eliezer,Person.akiva,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»]
  omega

theorem firstDifference (n : Nat) :
    (∃ q, within «rabbi-yishmael-b-elisha» n q ∧ ¬ within Person.eliezer n q) ↔ 2 ≤ n := by
  simp [within,Person.eliezer,Person.akiva,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»]
  constructor
  · rintro ⟨_,h⟩
    omega
  · intro h
    exact ⟨n/2,by omega⟩

theorem secondDifference (n : Nat) :
    (∃ q, within «rabbi-tarfon» n q ∧ ¬ within «rabbi-yishmael-b-elisha» n q) ↔ 3 ≤ n := by
  simp [within,Person.eliezer,Person.akiva,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»]
  constructor
  · rintro ⟨_,h⟩
    omega
  · intro h
    exact ⟨n-1,by omega⟩

theorem allAccept (n q : Nat) :
    (within Person.eliezer n q ∧ within «rabbi-yishmael-b-elisha» n q ∧
      within «rabbi-tarfon» n q ∧ within Person.akiva n q) ↔ 0 < q ∧ 10*q ≤ n := by
  simp [within,Person.eliezer,Person.akiva,«rabbi-yishmael-b-elisha»,«rabbi-tarfon»]
  omega

end Talmud.HeaveBounds
