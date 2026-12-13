import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 2:3:6. Two different instructions about neighboring workshops.
MODEL: loom counts per room, and distances from two opposite walls for
a point location in whole cubits. Do not transfer one rule to the other.
-/

namespace Talmud.LoomRooms
open Catalog

def loomPlan (teacher : Person) (counts : List Nat) :=
  teacher = «rebbi-abime-b-tobi» ∧ ∀ n ∈ counts, n ≤ 1

theorem roomBound (xs : List Nat) (ok : loomPlan «rebbi-abime-b-tobi» xs) :
    xs.sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := ok.2 a (by simp)
    have ht := ih ⟨rfl,fun n hn => ok.2 n (by simp [hn])⟩
    simp only [List.sum_cons,List.length_cons]
    omega

theorem insufficientTotals :
    ∃ xs ys, xs.sum = ys.sum ∧ xs.length = ys.length ∧
      loomPlan «rebbi-abime-b-tobi» xs ∧ ¬loomPlan «rebbi-abime-b-tobi» ys := by
  refine ⟨[1,1],[2,0],rfl,rfl,?_⟩
  simp [loomPlan]

def site (teacher : Person) (w x : Nat) :=
  teacher = «rebbi-isaac-b-haqula» ∧ 4 ≤ x ∧ x+4 ≤ w

theorem minimumWidth (w : Nat) :
    (∃ x, site «rebbi-isaac-b-haqula» w x) ↔ 8 ≤ w := by
  constructor
  · rintro ⟨x,_,_,_⟩
    omega
  · exact fun h => ⟨4,rfl,by decide,h⟩

theorem twoLocations (w apart : Nat) :
    (∃ x y, site «rebbi-isaac-b-haqula» w x ∧
      site «rebbi-isaac-b-haqula» w y ∧ x+apart ≤ y) ↔ 8+apart ≤ w := by
  constructor
  · rintro ⟨x,y,⟨_,_,_⟩,⟨_,_,_⟩,_⟩
    omega
  · exact fun h => ⟨4,4+apart,⟨rfl,by decide,by omega⟩,⟨rfl,by omega,by omega⟩,by omega⟩

end Talmud.LoomRooms
