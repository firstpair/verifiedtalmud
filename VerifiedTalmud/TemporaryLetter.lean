import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:6. Hiyya bar Abba's recommendation and the alternative
wording transmitted by Dositheus among others.
MODEL: follow note 178 conditionally. The second letter has no stated
end, which does not itself prove permanent ordination.
-/
namespace Talmud.TemporaryLetter
open Catalog

def limited (agent : Person) (sent back t : Nat) :=
  agent = «rabbi-chiyya-b-abba» ∧ sent ≤ t ∧ t < back

def openTerm (report : Person) (sent t : Nat) :=
  report = «rebbi-dositheus» ∧ sent ≤ t

theorem difference (s r t : Nat) (h : s ≤ r) :
    ¬(limited «rabbi-chiyya-b-abba» s r t ↔ openTerm «rebbi-dositheus» s t) ↔ r ≤ t := by
  simp [limited,openTerm]
  omega

theorem observations (s r n : Nat) (h : s ≤ r) :
    (∀ t, t ≤ n → (limited «rabbi-chiyya-b-abba» s r t ↔ openTerm «rebbi-dositheus» s t)) ↔ n < r := by
  constructor
  · intro all
    have := all n (Nat.le_refl n)
    simp [limited,openTerm] at this
    omega
  · intro _ _ _
    simp [limited,openTerm]
    omega

theorem finiteData (s n : Nat) :
    ∃ r, s ≤ r ∧ ∀ t, t ≤ n →
      (limited «rabbi-chiyya-b-abba» s r t ↔ openTerm «rebbi-dositheus» s t) := by
  exact ⟨s+n+1,by omega,(observations _ _ _ (by omega)).mpr (by omega)⟩

end Talmud.TemporaryLetter
