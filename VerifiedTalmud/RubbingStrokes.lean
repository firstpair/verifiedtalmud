import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 76a:1-2. Yirmeya asks whether one back-and-forth counts as one or two rubbings.
MODEL: A complete cycle has three counted rubbings and five strikes. Count one-way movements separately and leave the dilemma unresolved.
-/
namespace Talmud.RubbingStrokes
open Catalog

def motion (asker : Person) (roundTrip : Bool) (cycles strokes strikes : Nat) :=
  asker=«rabbi-yirmeyah» ∧ strikes=5*cycles ∧ strokes=(if roundTrip then 6 else 3)*cycles

theorem ratio (n a b k : Nat) (h : motion «rabbi-yirmeyah» true n a k) (l : motion «rabbi-yirmeyah» false n b k) :
    a=2*b ∧ 5*b=3*k ∧ (a=b ↔ k=0) := by
  simp [motion] at *; omega

theorem reported (r : Bool) (n s : Nat) :
    motion «rabbi-yirmeyah» r n s 500 ↔ n=100 ∧ s=if r then 600 else 300 := by
  cases r <;> simp [motion] <;> omega

end Talmud.RubbingStrokes
