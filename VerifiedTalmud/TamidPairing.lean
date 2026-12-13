import VerifiedTalmud.Catalog

namespace Talmud.TamidPairing
open Catalog

/- SOURCE: Tamid 31a:2–9.
MODELING: Compare the ordering of handoffs here with the groups in Yoma 25b:12. Akiva is named only in Yoma. Restrict to the relative order of head, forelegs, and right hind leg, not the sequence of every service. -/

def grouping (speaker : Person) (head fore right : Nat) :=
  speaker = Person.akiva ∧ head = right ∧ right < fore

def handoffs (head fore right : Nat) := head < fore ∧ fore < right

theorem cannotReuse (h f r : Nat) (t : handoffs h f r) :
    ¬ grouping Person.akiva h f r := by
  unfold handoffs at t
  unfold grouping
  omega

theorem notEvenWeaklyMonotone (h f r : Nat) (t : handoffs h f r)
    (rank : Nat → Nat) (a : grouping Person.akiva (rank h) (rank f) (rank r)) :
    ¬ ∀ i j, i ≤ j → rank i ≤ rank j := by
  intro u
  exact Nat.not_le_of_gt a.2.2 (u f r (Nat.le_of_lt t.2))

theorem differentSchedules (n : Nat) :
    handoffs n (n+1) (n+2) ∧ grouping Person.akiva n (n+1) n := by
  simp [handoffs, grouping]

end Talmud.TamidPairing
