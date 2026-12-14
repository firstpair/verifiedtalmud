import VerifiedTalmud.Catalog

namespace Talmud.HoldingTwo
open Catalog

/- SOURCE: Shabbat 117b:9–10.
MODELING: Model Ashi’s observation and two readings of double bread as requiring at least two held or broken. Broken loaves are among those held. -/

def record (p : Person) (held : Nat) (broken : Nat) := p=«rav-ashi» ∧ held=2 ∧ broken=1

def double (held : Nat) := 2≤held

def strict (broken : Nat) := 2≤broken

theorem separatingWitness (held : Nat) (broken : Nat) : record «rav-ashi» held broken → double held ∧ ¬strict broken := by
  unfold record double strict at *
  grind

theorem restoringTheStrictReading (held : Nat) (broken : Nat) : record «rav-ashi» held broken → ∀ n : Nat, (strict (broken+n) ∧ broken+n≤held) ↔ n=1 := by
  unfold record strict at *
  grind

end Talmud.HoldingTwo
