import VerifiedTalmud.Catalog

namespace Talmud.SingleOrDoubleSource
open Catalog

/- SOURCE: Keritot 3a:14–15.
MODELING: Scale Abbahu's comparison over independent instances of the paired case. Assume additive accounting across groups and an unchanged background count. The two-versus-one classification is the textual input. -/

def two (p : Person) (groups : Nat) (otherCount : Nat) (ishmael : Nat) := p=«rabbi-yishmael-b-elisha» ∧ ishmael=2*groups+otherCount

def one (p : Person) (groups : Nat) (otherCount : Nat) (akiva : Nat) := p=Person.akiva ∧ akiva=groups+otherCount

theorem recoveringRepetitions (groups : Nat) (otherCount : Nat) (ishmael : Nat) (akiva : Nat) : two «rabbi-yishmael-b-elisha» groups otherCount ishmael → one Person.akiva groups otherCount akiva → ishmael-akiva=groups ∧ akiva≤ishmael := by
  unfold two one at *
  grind

theorem backgroundDiagnostic (groups : Nat) (otherCount : Nat) (ishmael : Nat) (akiva : Nat) : two «rabbi-yishmael-b-elisha» groups otherCount ishmael → one Person.akiva groups otherCount akiva → (ishmael=2*akiva ↔ otherCount=0) := by
  unfold two one at *
  grind

end Talmud.SingleOrDoubleSource
