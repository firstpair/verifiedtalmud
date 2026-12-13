import VerifiedTalmud.Catalog

namespace Talmud.PrepaidLease
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:2:1–2.
MODELING: Focus on the challenge to Judah from the precedent of Boethos. Binary allocation of all yield to seller or buyer. Do not conflate the initial rental example with this field sale. -/

def verdict (speaker : Person) (seller : Prop) :=
  speaker = «rabbi-yehudah-b-ilai» ∧ (seller ∨ ¬ seller)
def precedent (actor : Person) (seller : Prop) :=
  actor = «boetius-b-zenon» ∧ seller
def narrow (seller : Prop) := seller

theorem noTest {s} (h : precedent «boetius-b-zenon» s) :
    narrow s ∧ verdict «rabbi-yehudah-b-ilai» s := by
  exact ⟨h.2,rfl,Or.inl h.2⟩

theorem divergence (s : Prop) :
    verdict «rabbi-yehudah-b-ilai» s ∧ ¬ narrow s ↔
    ¬ precedent «boetius-b-zenon» s := by
  by_cases a : s <;> simp [verdict,narrow,precedent,a]

theorem dataset (seller : Nat → Prop) :
    (∀ i, verdict «rabbi-yehudah-b-ilai» (seller i) ↔ narrow (seller i)) ↔
    ∀ i, seller i := by
  simp [verdict,narrow,Classical.em]

end Talmud.PrepaidLease
