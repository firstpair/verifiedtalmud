import VerifiedTalmud.Catalog

namespace Talmud.FestivalDeadline
open Catalog

/- SOURCE: Beitzah 20b:6.
MODELING: Beit Hillel’s rejoinder. Model a finite inclusive opportunity, independently of eligibility to serve on particular days. -/

def window (first : Nat) (last : Nat) (day : Nat) := first≤day ∧ day≤last

theorem flexibleDeadline (first : Nat) (last : Nat) : first<last → window first last first ∧ window first last last ∧ ¬window first last (last+1) := by
  unfold window at *
  grind

theorem remainingInterval (first : Nat) (last : Nat) (day : Nat) : window first last day → ((∃ d, day<d ∧ window first last d) ↔ day<last) := by
  unfold window at *
  intro hday
  constructor
  · rintro ⟨d,h,_,k⟩; omega
  · intro h; exact ⟨day+1,by omega,by omega,by omega⟩

end Talmud.FestivalDeadline
