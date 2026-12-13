import VerifiedTalmud.Catalog
/-! 46a:2–3. DISPUTE Compare all required acts with a single completed act. The count abstracts from the identities of the rites. -/
namespace Talmud.NazirFinalRites
open Catalog

def permit (p : Option Person) (done total : Nat) :=
  done ≤ total ∧ (if p = some «rabbi-eliezer-b-hyrcanus» then total ≤ done else 0 < done)

theorem window (d n : Nat) :
    (permit none d n ∧ ¬permit (some «rabbi-eliezer-b-hyrcanus») d n) ↔ 0 < d ∧ d < n := by
  simp [permit]; omega

theorem possible (n : Nat) :
    (∃ d, permit none d n ∧ ¬permit (some «rabbi-eliezer-b-hyrcanus») d n) ↔ 2 ≤ n := by
  simp only [window]
  constructor
  · rintro ⟨d,h,k⟩; omega
  · intro h; exact ⟨1,by omega,by omega⟩

end Talmud.NazirFinalRites
