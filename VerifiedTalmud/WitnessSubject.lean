import VerifiedTalmud.Catalog

namespace Talmud.WitnessSubject
open Catalog

/- SOURCE: Sotah 2b:19.
MODELING: Yose son of Judah limits the single-witness concession. Model the seclusion threshold as requiring more than one for this distinction only. -/

def special (p : Person) (witnesses : Nat) := p=«rabbi-yose-b-yehudah» ∧ 1≤witnesses

def seclusion (witnesses : Nat) := 1<witnesses

theorem separatingCount (witnesses : Nat) : special «rabbi-yose-b-yehudah» witnesses ∧ ¬seclusion witnesses ↔ witnesses=1 := by
  unfold special seclusion at *
  grind

theorem additionalWitness (witnesses : Nat) : special «rabbi-yose-b-yehudah» witnesses ↔ seclusion (witnesses+1) := by
  unfold special seclusion at *
  grind

end Talmud.WitnessSubject
