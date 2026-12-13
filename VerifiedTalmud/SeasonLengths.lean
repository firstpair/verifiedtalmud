import VerifiedTalmud.Catalog

namespace Talmud.SeasonLengths
open Catalog

/- SOURCE: Niddah 65b:5–6.
MODELING: Compare day or night with half of each. Use doubled lengths to avoid rounding. Hana She’ona names the first wording of the report through Rabba bar bar Hana. The alternative patronymic Hana bar She’ona remains unresolved. -/

def duration (via : Person) (day night doubled : Nat) :=
  (via=«rabbi-chiyya-b-abba» ∧ (doubled=2*day ∨ doubled=2*night)) ∨
  (via=«rabbi-hana-sheona» ∧ doubled=day+night)

theorem agree (d n : Nat) :
    (∃ x, duration «rabbi-chiyya-b-abba» d n x ∧ duration «rabbi-hana-sheona» d n x) ↔ d=n := by
  have h : «rabbi-chiyya-b-abba» ≠ «rabbi-hana-sheona» := by decide
  simp [duration,h,Ne.symm h]
  omega

theorem stable (d n a b x : Nat) (h : d+n=a+b) :
    duration «rabbi-hana-sheona» d n x ↔ duration «rabbi-hana-sheona» a b x := by
  have ne : «rabbi-hana-sheona» ≠ «rabbi-chiyya-b-abba» := by decide
  simp [duration,ne,h]

theorem midpoint (d n x : Nat) (e : duration «rabbi-hana-sheona» d n x)
    (h : n<d) : 2*n<x ∧ x<2*d ∧ x-2*n=2*d-x := by
  have ne : «rabbi-hana-sheona» ≠ «rabbi-chiyya-b-abba» := by decide
  simp [duration,ne] at e
  omega

end Talmud.SeasonLengths
