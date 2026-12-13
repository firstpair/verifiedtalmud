import VerifiedTalmud.Catalog

namespace Talmud.CisternPositions
open Catalog
set_option autoImplicit false

def test (p : Person) (h : Nat) (l a u : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ((a ↔ 10≤h ∧ l) ∧ (u ↔ 10≤h ∧ ¬l))

theorem joint (h : Nat) (l a u : Prop) (x : test «rabban-shimon-b-gamliel-(ii)» h l a u) : (¬a ∧ ¬u) ↔ h<10 := by
  unfold test at *
  grind

theorem divergence (h : Nat) (l a u : Prop) (x : test «rabban-shimon-b-gamliel-(ii)» h l a u) (k : 10≤h) : (a ↔ ¬u) ∧ (a ↔ l) := by
  unfold test at *
  grind

end Talmud.CisternPositions
