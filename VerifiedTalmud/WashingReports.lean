import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 40a:2-5. Rav’s first formulation allows successive washing, while Shmuel limits the parts. Rabba reports a different, refuted formulation.
MODEL: Consider sequential washing only. Count distinct parts within and beyond the list. The alternative report requires leaving a part. No inference to practice.
-/
namespace Talmud.WashingReports
open Catalog

def allows (v : Person) (extra : Nat) := v=«rav» ∨ extra=0
def report (v : Person) (listed extra total : Nat) := v=«rabbah-b-nachmani» ∧ listed+extra<total

theorem middle (l n : Nat) :
    (∃ e, allows «rav» e ∧ ¬allows «shmuel-(amora)» e ∧ report «rabbah-b-nachmani» l e n) ↔ l+2≤n := by
  simp [allows,report,«rav»,«shmuel-(amora)»,«rabbah-b-nachmani»]; constructor
  · rintro ⟨e,h⟩; omega
  · intro h; exact ⟨0,by omega⟩

theorem lastPart (l e n : Nat) (h : l+e=n) (k : l<n) :
    allows «rav» e ∧ ¬allows «shmuel-(amora)» e ∧ ¬report «rabbah-b-nachmani» l e n := by
  simp [allows,report,«rav»,«shmuel-(amora)»]; omega

end Talmud.WashingReports
