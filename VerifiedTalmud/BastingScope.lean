import VerifiedTalmud.Catalog

namespace Talmud.BastingScope
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:3:1–2.
MODELING: Bisna’s case of cooking in oil is contrasted with the Mishnah’s limited basting language. Test only whether the basting precedent covers a group of cases. No further remedy is inferred. -/

def precedent (p : Person) (basted : Nat) (immersed : Nat) := p=«rebbi-bisna» ∧ (0<basted ∧ immersed=0)

theorem criterion (basted : Nat) (immersed : Nat) (h : basted+immersed>0) : ¬precedent «rebbi-bisna» basted immersed ↔ 0<immersed := by
  unfold precedent at *
  grind

theorem consequence (basted : Nat) (immersed : Nat) (k : Nat) (h : 0<immersed) : ¬precedent «rebbi-bisna» (basted+k) immersed := by
  unfold precedent at *
  grind

end Talmud.BastingScope
