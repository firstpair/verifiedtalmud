import VerifiedTalmud.Catalog

namespace Talmud.PumpkinRows
open Catalog

/- SOURCE: Jerusalem Kilayim 3:6:1,7. Yose son of the Snatcher and Meir
give different units for three pumpkins in Ishmael's name. The closing
comment orders the two versions, kor first. The same count in the second
reading follows the English and the elliptical Hebrew.
MODELING: Compare the areas expressly excluded, imagining the smaller
plot nested at the start of the larger and the same three plants together.
No extrapolation from density or geometry. Outside a stated exclusion
does not imply permission. Row clearances are a separate question. -/
def reported (transmitter teacher : Person) (seah kor x : Nat) :=
  teacher = «rabbi-yishmael-b-elisha» ∧
  ((transmitter = «rebbi-yose-b-the-snatcher-from-efrat» ∧ x < kor) ∨
   (transmitter = «rabbi-meir» ∧ x < seah))

theorem difference (s k x : Nat) :
    (reported «rebbi-yose-b-the-snatcher-from-efrat» «rabbi-yishmael-b-elisha» s k x ∧
    ¬ reported «rabbi-meir» «rabbi-yishmael-b-elisha» s k x) ↔ s ≤ x ∧ x < k := by
  simp [reported, «rebbi-yose-b-the-snatcher-from-efrat», «rabbi-meir», and_comm]

theorem containment (s k : Nat) :
    (∀ x, reported «rabbi-meir» «rabbi-yishmael-b-elisha» s k x →
      reported «rebbi-yose-b-the-snatcher-from-efrat» «rabbi-yishmael-b-elisha» s k x) ↔ s ≤ k := by
  simp [reported, «rebbi-yose-b-the-snatcher-from-efrat», «rabbi-meir»]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hn
    exact (Nat.lt_irrefl k) (h k hn)
  · intro h x hx
    omega

theorem strictLoss (s k : Nat) (h : s < k) :
    ∃ x, reported «rebbi-yose-b-the-snatcher-from-efrat» «rabbi-yishmael-b-elisha» s k x ∧
      ¬ reported «rabbi-meir» «rabbi-yishmael-b-elisha» s k x := by
  exact ⟨s, (difference s k s).mpr ⟨Nat.le_refl _,h⟩⟩

def rowSpace (speaker : Person) (cubitsize width : Nat) :=
  speaker = «rabbi-yose-b-chalafta» ∧ 4 * cubitsize ≤ width

theorem stricter (c : Nat) :
    (∃ width, 6 ≤ width ∧ ¬ rowSpace «rabbi-yose-b-chalafta» c width) ↔ 2 ≤ c := by
  simp only [rowSpace, eq_self, true_and]
  exact ⟨by rintro ⟨w,h,h'⟩; omega, fun h => ⟨6,by omega,by omega⟩⟩

theorem growthBoundary (width taken c : Nat) (h : rowSpace «rabbi-yose-b-chalafta» c width)
    (hc : 0 < c) :
    ¬ rowSpace «rabbi-yose-b-chalafta» c (width - taken) ↔ width - 4*c < taken := by
  simp only [rowSpace, eq_self, true_and] at *
  omega

end Talmud.PumpkinRows
