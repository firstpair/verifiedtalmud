import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:8:1,3.
MODEL: Dough mixed at s and kneaded by f. Compare reaching the
separation stage before the holiday in two different classes of dough.
-/

namespace Talmud.FestivalKneading
open Catalog

def reached (reader : Person) (s f b : Nat) : Prop :=
  (reader = «rebbi-yose-b-rebbu-abun» ∧ s < b) ∨
  (reader = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ f < b)

theorem straddles (s f b : Nat) :
    (reached «rebbi-yose-b-rebbu-abun» s f b ∧
     ¬ reached «rebbi-samuel-the-brother-of-rebbi-berekhiah» s f b) ↔
     s < b ∧ b ≤ f := by
  simp [reached,«rebbi-yose-b-rebbu-abun»,«rebbi-samuel-the-brother-of-rebbi-berekhiah»]

theorem ordered (s f b : Nat) (h : s ≤ f)
    (e : reached «rebbi-samuel-the-brother-of-rebbi-berekhiah» s f b) :
    reached «rebbi-yose-b-rebbu-abun» s f b := by
  simp [reached,«rebbi-yose-b-rebbu-abun»,«rebbi-samuel-the-brother-of-rebbi-berekhiah»] at e ⊢
  omega

theorem everyBoundary (s f : Nat) (h : s ≤ f) :
    (∀ b, reached «rebbi-yose-b-rebbu-abun» s f b ↔
       reached «rebbi-samuel-the-brother-of-rebbi-berekhiah» s f b) ↔ s = f := by
  simp [reached,«rebbi-yose-b-rebbu-abun»,«rebbi-samuel-the-brother-of-rebbi-berekhiah»]
  constructor
  · intro e
    have := e f
    omega
  · intro e
    simp [e]

theorem delay (s d : Nat) (h : 0 < d) :
    reached «rebbi-yose-b-rebbu-abun» s (s+d) (s+d) ∧
    ¬ reached «rebbi-samuel-the-brother-of-rebbi-berekhiah» s (s+d) (s+d) := by
  exact (straddles _ _ _).mpr ⟨by omega,by omega⟩

end Talmud.FestivalKneading
