import VerifiedTalmud.Catalog
/-! 2:4:2. SOURCE Yose son of Bun on separate clearances. MODELING compare all three four-cubit criteria together, before the alternative width formulation. -/
namespace Talmud.WindowDistances
open Catalog

def clear (teacher : Person) (above below facing : Nat) :=
  teacher = «rebbi-yose-b-rebbu-abun» ∧ 4 ≤ above ∧ 4 ≤ below ∧ 4 ≤ facing

theorem minimum (a b f : Nat) : clear «rebbi-yose-b-rebbu-abun» a b f ↔ 4 ≤ min a (min b f) := by
  simp [clear]
  omega

theorem leastRepair (a b f k : Nat) :
    clear «rebbi-yose-b-rebbu-abun» (a+k) (b+k) (f+k) ↔ max (4-a) (max (4-b) (4-f)) ≤ k := by
  simp [clear]
  omega

theorem cannotPool : ¬ clear «rebbi-yose-b-rebbu-abun» 3 4 5 ∧ clear «rebbi-yose-b-rebbu-abun» 4 4 4 := by
  simp [clear]

end Talmud.WindowDistances
