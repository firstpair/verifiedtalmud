import VerifiedTalmud.Catalog

namespace Talmud.SukkahShadeEquality
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:1:18.
MODELING: Test the inferred equality boundary against the stricter inference. Treat a possible decline of shade as a sensitivity parameter, keeping sunlight fixed. No physical rate is asserted. -/

def weak (sun : Nat) (shade : Nat) := sun≤shade

def strict (sun : Nat) (shade : Nat) := sun<shade

def stable (sun : Nat) (shade : Nat) (loss : Nat) := sun+loss≤shade

theorem exactDisagreement (sun : Nat) (shade : Nat) : weak sun shade ∧ ¬strict sun shade ↔ sun=shade := by
  unfold weak strict at *
  grind

theorem smallestMargin (sun : Nat) (shade : Nat) (loss : Nat) : (stable sun shade 1 ↔ strict sun shade) ∧ (0<loss → stable sun shade loss → strict sun shade) := by
  unfold strict stable at *
  grind

end Talmud.SukkahShadeEquality
