import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:1:3. Simon instructs the calculators to avoid both collisions, protecting the willow if forced to choose. Compare :1.
MODEL: A schedule has a single Sabbath during the seven days. Encode preferred, fallback and rejected schedules by rank.
-/
namespace Talmud.WillowPriority
open Catalog

def rank (v : Person) (shofar : Bool) (day : Nat) :=
  if v=«rabbi-simon» ∧ day=7 then 2 else if shofar then 1 else 0
def willow (day : Nat) := if day=7 then 7 else 6

theorem fewer (b : Bool) (d : Nat) :
    rank «rabbi-simon» b d ≤ 1 ↔ willow d = 6 := by
  by_cases h : d=7 <;> cases b <;> simp [rank,willow,h]

theorem strict (d : Nat) (h : d≠7) (b : Bool) :
    rank «rabbi-simon» false d < rank «rabbi-simon» true d ∧
    rank «rabbi-simon» true d < rank «rabbi-simon» b 7 := by
  simp [rank,h]

end Talmud.WillowPriority
