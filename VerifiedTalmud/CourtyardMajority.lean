import VerifiedTalmud.Catalog

namespace Talmud.CourtyardMajority
open Catalog

/- SOURCE: Pesachim 94b:12.
MODELING: Use a strict majority among those in the courtyard under the position attributed via Yose to Eliezer. Compare adding only pure outsiders. -/

def localRule (p : Person) (impure : Nat) (pure : Nat) := p=Person.eliezer ∧ pure<impure

def broader (impure : Nat) (pure : Nat) (outsidePure : Nat) := pure+outsidePure<impure

theorem reversalThreshold (impure : Nat) (pure : Nat) (outsidePure : Nat) : localRule Person.eliezer impure pure → (¬broader impure pure outsidePure ↔ impure-pure≤outsidePure) := by
  unfold localRule broader at *
  grind

theorem noReverseChange (impure : Nat) (pure : Nat) (outsidePure : Nat) : (broader impure pure outsidePure → localRule Person.eliezer impure pure) ∧ ¬localRule Person.eliezer pure pure := by
  unfold localRule broader at *
  grind

end Talmud.CourtyardMajority
