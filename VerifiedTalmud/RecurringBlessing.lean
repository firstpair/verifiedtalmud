import VerifiedTalmud.Catalog

namespace Talmud.RecurringBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 3:4:4.
MODELING: For one or more occasions compare the practice of Hiyya son of Rav with Rav Huna’s single blessing. -/

def repeated (p : Person) (occasions : Nat) (count : Nat) := p=«rav-hiyya-b-rav» ∧ count=occasions

def single (p : Person) (count : Nat) := p=«rav-huna» ∧ count=1

theorem coincidence (occasions : Nat) (count : Nat) : repeated «rav-hiyya-b-rav» occasions count ∧ single «rav-huna» count ↔ occasions=1 ∧ count=1 := by
  unfold repeated single at *
  grind

theorem laterOccasions (occasions : Nat) (count : Nat) : 0<occasions → repeated «rav-hiyya-b-rav» occasions count → count-1+1=occasions ∧ (1<count ↔ 2≤occasions) := by
  unfold repeated at *
  grind

end Talmud.RecurringBlessing
