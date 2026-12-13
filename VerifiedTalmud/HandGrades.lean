import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah  2:5:2. Shimon ben Elazar in Meir's name contrasts first degree
for ordinary food with second for terumah. The anonymous reply says
that the latter already suffices for separation.
MODEL: an ordered scale where smaller numbers are more severe.
A policy with cutoff k separates at positive degrees at most k.
-/
namespace Talmud.HandGrades
open Catalog

def testimony (source teacher : Person) (ordinary heave : Nat) :=
  source = «rabbi-shimon-b-elazar» ∧ teacher = «rabbi-meir» ∧ ordinary = 1 ∧ heave = 2

def separate (k degree : Nat) := 0 < degree ∧ degree ≤ k

theorem difference (a b k : Nat)
    (r : testimony «rabbi-shimon-b-elazar» «rabbi-meir» a b) :
    ¬(separate k a ↔ separate k b) ↔ k = 1 := by
  unfold testimony at r
  unfold separate
  omega

theorem indistinguishable (a b : Nat)
    (r : testimony «rabbi-shimon-b-elazar» «rabbi-meir» a b) :
    a ≠ b ∧ ∀ k, separate k b → separate k a := by
  unfold testimony at r
  unfold separate
  exact ⟨by omega,fun _ _ => by omega⟩

theorem noRecovery (a b k : Nat)
    (r : testimony «rabbi-shimon-b-elazar» «rabbi-meir» a b)
    (enough : separate k b) :
    ¬∃ f : Prop → Nat, f (separate k a) = a ∧ f (separate k b) = b := by
  rintro ⟨f,ha,hb⟩
  have pair := indistinguishable a b r
  rw [propext (iff_of_true (pair.2 k enough) enough), hb] at ha
  exact pair.1 ha.symm

end Talmud.HandGrades
