import VerifiedTalmud.Catalog

namespace Talmud.AlleyExtentTest
open Catalog

/- SOURCE: Shabbat 130b:6.
MODELING: Test the end-to-end incident against an alternative uniform distance cap within the unmerged alley. Coordinates are oriented toward the far end. -/

def within (length : Nat) (startPoint : Nat) (endPoint : Nat) := startPoint≤endPoint ∧ endPoint≤length

def limited (startPoint : Nat) (endPoint : Nat) (cap : Nat) := endPoint≤startPoint+cap

theorem endpointNecessity (length : Nat) (cap : Nat) : (∀ i j, within length i j → limited i j cap) → length≤cap := by
  unfold within limited at *
  intro h
  have := h 0 length (by grind)
  grind

theorem incidentSuffices (length : Nat) (startPoint : Nat) (endPoint : Nat) (cap : Nat) : limited 0 length cap → within length startPoint endPoint → limited startPoint endPoint cap := by
  unfold within limited at *
  grind

end Talmud.AlleyExtentTest
