import VerifiedTalmud.Catalog

namespace Talmud.HeapInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:3:10.
MODELING: Use a start, a later completion and an interruption. A stage counts only if it occurs strictly before the interruption. The source’s burning example falls between stages. No claim about simultaneous events is intended. -/

def incurred (p : Person) (start finish stop : Nat) :=
  (p = «rabbi-chiyya-b-abba» ∧ start < stop) ∨
  (p = «rabbi-shmuel-b-yitzhak» ∧ finish < stop)

theorem gap (a b t : Nat) :
    (incurred «rabbi-chiyya-b-abba» a b t ∧ ¬incurred «rabbi-shmuel-b-yitzhak» a b t)
      ↔ a < t ∧ t ≤ b := by
  have h : «rabbi-chiyya-b-abba» ≠ «rabbi-shmuel-b-yitzhak» := by decide
  unfold incurred
  grind

theorem interior (a b : Nat) :
    (∃ t < b, incurred «rabbi-chiyya-b-abba» a b t ∧ ¬incurred «rabbi-shmuel-b-yitzhak» a b t)
    ↔ a+1 < b := by
  simp only [gap]
  constructor
  · rintro ⟨_,_,_,_⟩
    omega
  · exact fun h => ⟨a+1,h,by omega⟩

theorem entailment (a b t : Nat) (h : a ≤ b)
    (k : incurred «rabbi-shmuel-b-yitzhak» a b t) :
    incurred «rabbi-chiyya-b-abba» a b t := by
  have ne : «rabbi-chiyya-b-abba» ≠ «rabbi-shmuel-b-yitzhak» := by decide
  unfold incurred at *
  grind

end Talmud.HeapInterruption
