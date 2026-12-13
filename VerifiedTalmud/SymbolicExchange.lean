import VerifiedTalmud.Catalog

namespace Talmud.SymbolicExchange
open Catalog

/- SOURCE: Kiddushin 3a:5–7.
MODELING: Huna accepts the canopy, so test the suggested exclusion of exchange. Assume symbolic exchange works for fields even below a peruta and that betrothal requires at least a peruta for such a transfer. -/

def symbolicExchange (p : Person) (transferable : Prop) (value : Nat) (peruta : Nat) := p=«rav-huna» ∧ (transferable ∧ value<peruta)

theorem criterion (transferable : Prop) (value : Nat) (peruta : Nat) (h : symbolicExchange «rav-huna» transferable value peruta) : ¬(transferable → peruta≤value) := by
  unfold symbolicExchange at *
  grind

theorem consequence (peruta : Nat) : symbolicExchange «rav-huna» True (peruta-1) peruta ↔ 0<peruta := by
  unfold symbolicExchange at *
  grind

end Talmud.SymbolicExchange
