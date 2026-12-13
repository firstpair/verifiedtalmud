import VerifiedTalmud.Catalog

namespace Talmud.ContinuousArkWatch
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:1:3.
MODELING: Rabbi Zeira invokes one watcher for the entire day rather than successive watchers. Test a proposed handoff with shifts starting at opening and ending at close. -/

def one (p : Person) (start : Nat) (finish : Nat) (firstEnd : Nat) (secondStart : Nat) := p=«rav-zera» ∧ (finish≤firstEnd ∨ secondStart≤start)

def covered (firstEnd : Nat) (secondStart : Nat) := secondStart≤firstEnd

theorem continuousButDivided (start : Nat) (finish : Nat) (firstEnd : Nat) (secondStart : Nat) : start<secondStart → secondStart≤firstEnd → firstEnd<finish → covered firstEnd secondStart ∧ ¬one «rav-zera» start finish firstEnd secondStart := by
  unfold one covered at *
  grind

theorem boundaryOfCompliance (start : Nat) (finish : Nat) (firstEnd : Nat) (secondStart : Nat) : firstEnd<finish → (one «rav-zera» start finish firstEnd secondStart ↔ secondStart≤start) := by
  unfold one at *
  grind

end Talmud.ContinuousArkWatch
