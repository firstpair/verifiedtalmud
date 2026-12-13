import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 50b:8. Benjamin bar Yefet transmits Elazar's reading of Judah. A handbreadth or a strict majority reaches the limit.
MODEL: Integer measurement units. Compare the two thresholds, independent of literal animal size.
-/
namespace Talmud.MeasureOrMajority
open Catalog

def limit (report : Person) (n hand tear : Nat) :=
  report = «rebbi-benjamin-bar-jephet» ∧ (hand ≤ tear ∨ n < 2*tear)

theorem cutoff (n h t : Nat) :
    limit «rebbi-benjamin-bar-jephet» n h t ↔ min h (n/2+1) ≤ t := by
  simp [limit]; omega

theorem majorityOnly (n h : Nat) :
    (∃ t, limit «rebbi-benjamin-bar-jephet» n h t ∧ t < h) ↔ n/2+1 < h := by
  simp only [cutoff]
  constructor
  · rintro ⟨t,q,r⟩; omega
  · intro q; exact ⟨n/2+1, by omega,q⟩

theorem equalHalf (h : Nat) :
    limit «rebbi-benjamin-bar-jephet» (2*h) h h ∧ ¬ (2*h < 2*h) := by
  simp [limit]

end Talmud.MeasureOrMajority
