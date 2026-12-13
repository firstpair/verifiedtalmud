import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:10:5. The proposed camp sizes and Abuna's objection.
MODEL: a minimum size is tested against a positive example. A group's
arrival at another camp does not identify its members with that camp.
-/
namespace Talmud.CampNumbers
open Catalog

def delegation (sender host : Person) (n : Nat) :=
  sender = «king-david» ∧ host = «naval» ∧ n = 10

def camp (view : Person) (n : Nat) :=
  ((view = «rabbi-yochanan-b-napacha» ∨ view = «rabbi-yehudah-b-pazi») ∧ 10 ≤ n) ∨
  (view = «rabbi-yehudah-b-ilai» ∧ 12000 ≤ n)

theorem distinguishes (n : Nat) (h : delegation «king-david» «naval» n) :
    camp «rabbi-yochanan-b-napacha» n ∧ camp «rabbi-yehudah-b-pazi» n ∧
      ¬camp «rabbi-yehudah-b-ilai» n := by
  rw [h.2.2]
  simp [camp,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-pazi»,«rabbi-yehudah-b-ilai»]

theorem identified (n : Nat) (h : delegation «king-david» «naval» n) (k : Nat) :
    (k ≤ n ∧ ∀ m, m < n → ¬k ≤ m) ↔ k = 10 := by
  rw [h.2.2]
  constructor
  · intro a
    have := a.2 9 (by decide)
    omega
  · intro h
    exact ⟨by omega,fun m e => by omega⟩

def arrival (traveler : Person) (groupSize campSize minimum : Nat) :=
  traveler = «gideon» ∧ groupSize = 100 ∧ minimum ≤ campSize

theorem separateGroups (k : Nat) :
    (∃ g c, arrival «gideon» g c k ∧ g < k) ↔ 100 < k := by
  constructor
  · rintro ⟨g,c,h,e⟩
    rwa [h.2.1] at e
  · exact fun h => ⟨100,k,⟨rfl,rfl,Nat.le_refl _⟩,h⟩

theorem allDisagree (n : Nat) :
    (camp «rabbi-yehudah-b-pazi» n ∧ ¬camp «rabbi-yehudah-b-ilai» n) ↔
      10 ≤ n ∧ n < 12000 := by
  simp [camp,«rabbi-yehudah-b-pazi»,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»]

end Talmud.CampNumbers
