import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveGroups
open Catalog

/- SOURCE: Sanhedrin 77a:4.
MODELING: Isolate Ashi’s turnover argument about group identity, setting aside legal consequences. Track initial and later membership by count. Retained counts exactly those present in both. -/

def turnover (p : Person) (retained : Nat) (arrivals : Nat) (later : Nat) := p=«rav-ashi» ∧ retained=0 ∧ later=retained+arrivals

theorem equalTotals (initial : Nat) (retained : Nat) (arrivals : Nat) (later : Nat) : turnover «rav-ashi» retained arrivals later → initial=later → 0<initial → arrivals=initial ∧ retained<initial := by
  unfold turnover at *
  grind

theorem countsAlone (retained : Nat) (arrivals : Nat) (later : Nat) : later=retained+arrivals → arrivals<later → 0<retained ∧ ¬turnover «rav-ashi» retained arrivals later := by
  unfold turnover at *
  grind

end Talmud.SuccessiveGroups
