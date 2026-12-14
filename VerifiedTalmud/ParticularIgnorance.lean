import VerifiedTalmud.Catalog

namespace Talmud.ParticularIgnorance
open Catalog

/- SOURCE: Keritot 3b:2–3.
MODELING: Compare Pappa’s distinction of general and particular knowledge with the anonymous adult example. Interpret the particular case as involving another material where indicated. -/

def gap (p : Person) (general : Prop) (particular : Prop) := p=«rav-pappa» ∧ general ∧ ¬particular

def mistake (general : Prop) (particular : Prop) (silver : Prop) (other : Prop) := silver ∧ (particular ↔ ¬other) ∧ general

theorem scope (general : Prop) (particular : Prop) (silver : Prop) (other : Prop) : mistake general particular silver other → (gap «rav-pappa» general particular ↔ other) := by
  unfold gap mistake at *
  grind

theorem explanationInsufficientlySpecific  : gap «rav-pappa» True False ∧ ¬mistake True False False True ∧ mistake True False True True := by
  unfold gap mistake at *
  grind

end Talmud.ParticularIgnorance
