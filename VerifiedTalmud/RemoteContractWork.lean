import VerifiedTalmud.Catalog

namespace Talmud.RemoteContractWork
open Catalog

/- SOURCE: Moed Katan 12a:2–3.
MODELING: Pappa excludes a neighboring town and Mesharshiyya adds a time restriction. Assume the ordinary contract case and the day alternatives in the passage. -/

def place (p : Person) (outside : Prop) (nearTown : Prop) := p=«rav-pappa» ∧ outside ∧ ¬nearTown

def combined (p : Person) (outside : Prop) (nearTown : Prop) (intermediate : Prop) := p=«rav-mesharshiya» ∧ outside ∧ ¬nearTown ∧ ¬intermediate

theorem newExclusion (outside : Prop) (nearTown : Prop) (intermediate : Prop) : place «rav-pappa» outside nearTown ∧ ¬combined «rav-mesharshiya» outside nearTown intermediate ↔ outside ∧ ¬nearTown ∧ intermediate := by
  unfold place combined at *
  grind

theorem insufficientDistance (nearTown : Prop) (intermediate : Prop) : nearTown ∨ intermediate → ¬combined «rav-mesharshiya» True nearTown intermediate ∧ ¬combined «rav-mesharshiya» False nearTown intermediate := by
  unfold combined at *
  grind

end Talmud.RemoteContractWork
