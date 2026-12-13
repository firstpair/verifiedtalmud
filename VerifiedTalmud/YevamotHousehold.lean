import VerifiedTalmud.Catalog

namespace Talmud.YevamotHousehold
open Catalog

/- SOURCE: Jerusalem Yevamot 4:12:3.
MODELING: Reconstruct only the arithmetic of the homiletic account
of Obed Edom's household. Use the text's subtotals of sixteen
per month, six additional and eight already counted. No empirical
claim about births, historical chronology or human biology. -/

def tally (subject : Person) (months other existing total : Nat) :=
  subject = «obed-edom» ∧ total = 16*months + other + existing

theorem residual (m t : Nat) :
    (∃ a b, tally «obed-edom» m a b t) ↔ 16*m ≤ t := by
  constructor
  · rintro ⟨_,_,_,e⟩
    omega
  · intro h
    exact ⟨t-16*m,0,rfl,by omega⟩

theorem period (m t : Nat) (h : tally «obed-edom» m 6 8 t) :
    t = 62 ↔ m = 3 := by
  unfold tally at h
  omega

theorem component (a b : Nat) :
    tally «obed-edom» 3 a b 62 ↔ a+b = 14 := by
  simp [tally]
  omega

theorem intermediate (a b : Nat) (h : tally «obed-edom» 3 a b 62) :
    48+a = 54 ↔ a = 6 ∧ b = 8 := by
  have := (component a b).mp h
  omega

theorem flexibleRate (rate : Nat) :
    (3*rate+6+8 = 62) ↔ rate = 16 := by omega

end Talmud.YevamotHousehold
