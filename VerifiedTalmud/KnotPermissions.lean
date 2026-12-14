import VerifiedTalmud.Catalog

namespace Talmud.KnotPermissions
open Catalog

/- SOURCE: Shabbat 111b:8–9.
MODELING: In the Gemara’s initial difficulty, lack of liability accompanies prohibition for the intermediate class, but the garment example permits tying. Treat permission as absence of prohibition. -/

def meaning (liable : Prop) (forbidden : Prop) (permitted : Prop) := (permitted ↔ ¬forbidden) ∧ (liable → forbidden)

def intermediate (liable : Prop) (forbidden : Prop) := ¬liable ∧ forbidden

theorem classBoundary (liable : Prop) (forbidden : Prop) (permitted : Prop) : meaning liable forbidden permitted → ¬liable → (¬intermediate liable forbidden ↔ permitted) := by
  unfold meaning intermediate at *
  grind

theorem noGeneralInference  : meaning False True False ∧ meaning False False True ∧ ¬meaning True False True := by
  unfold meaning at *
  grind

end Talmud.KnotPermissions
