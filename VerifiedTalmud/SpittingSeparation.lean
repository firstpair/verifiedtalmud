import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 3:1:3. Jeremiah transmits the four-cubit interval from prayer to spitting and the reverse case follows.
MODEL: Trace prayer, spitting, prayer along a straight path. Apply both intervals to successive gaps.
-/
namespace Talmud.SpittingSeparation
open Catalog

def test (v : Person) (first middle last : Nat) := v=«rabbi-yirmeyah» ∧ first+4≤middle ∧ middle+4≤last

theorem criterion (f l : Nat) :
    (∃ m, test «rabbi-yirmeyah» f m l) ↔ f+8≤l := by
  constructor
  · rintro ⟨m,_,h,k⟩
    omega
  · intro h
    exact ⟨f+4,rfl,by omega⟩

theorem boundary (f m : Nat) :
    test «rabbi-yirmeyah» f m (f+8) ↔ m=f+4 := by
  simp [test] at * <;> grind

end Talmud.SpittingSeparation
