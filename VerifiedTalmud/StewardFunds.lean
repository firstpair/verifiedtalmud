import VerifiedTalmud.Catalog

namespace Talmud.StewardFunds
open Catalog

/- SOURCE: Bava Batra 11a:2.
MODELING: Benjamin is the charity steward in the drought. Count the mother separately from her seven sons. Model a hypothetical funding requirement of one unit per person to isolate the empty-fund inference. The reported twenty-two added years are not a general reward formula. -/

def sustained (steward : Person) (fund privateFunds children : Nat) :=
  steward=«benjamin-the-just» ∧ children+1 ≤ fund+privateFunds

theorem contribution (f p n : Nat) :
    sustained «benjamin-the-just» f p n ↔ n+1-f ≤ p := by
  simp [sustained]
  omega

theorem emptyFund (p : Nat) :
    sustained «benjamin-the-just» 0 p 7 ↔ 8≤p := by
  rw [contribution]

theorem critical (f p n : Nat) :
    (sustained «benjamin-the-just» f p n ∧ ¬sustained «benjamin-the-just» f 0 n) ↔
    f ≤ n ∧ n+1 ≤ f+p := by
  simp [sustained]
  omega

theorem noUniformRate :
    ¬∃ years : Nat, years * (7+1) = 22 := by
  rintro ⟨n,h⟩
  omega

end Talmud.StewardFunds
