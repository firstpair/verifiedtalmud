import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 2:4:2. Resh Lakish mentions an average interval of thirty days. Johanan discusses a regular cycle even after three years, and Abbahu specifies seven days after the onset.
MODEL: test the time conditions in their separate settings. The long return is an example, not a legal maximum. All other qualifications are held fixed.
-/
namespace Talmud.ReturnPresumption
open Catalog

def longExample (v : Person) (regular : Prop) (years : Nat) :=
  v = «rabbi-yochanan-b-napacha» ∧ regular ∧ years=3

def elapsed (v : Person) (onset arrival : Nat) :=
  v = «rabbi-abahu» ∧ onset+7 ≤ arrival

theorem phaseMatters (y n : Nat) (regular : Prop)
    (exampleCase : longExample «rabbi-yochanan-b-napacha» regular y)
    (lower : 30*y ≤ n) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ elapsed «rabbi-abahu» i n ∧ ¬elapsed «rabbi-abahu» j n := by
  unfold longExample at exampleCase
  exact ⟨n-7,n,by simp [elapsed]; omega⟩

theorem uncertainOnset (a b n : Nat) (order : a≤b) :
    ((∃ i, a≤i ∧ i≤b ∧ elapsed «rabbi-abahu» i n) ∧
     (∃ j, a≤j ∧ j≤b ∧ ¬elapsed «rabbi-abahu» j n)) ↔ a+7≤n ∧ n<b+7 := by
  constructor
  · rintro ⟨⟨i,_,_,hi⟩,⟨j,_,_,hj⟩⟩
    simp [elapsed] at hi hj
    omega
  · intro h
    exact ⟨⟨a,Nat.le_refl _,order,rfl,h.1⟩,⟨b,order,Nat.le_refl _,fun k => by have := k.2; omega⟩⟩

end Talmud.ReturnPresumption
