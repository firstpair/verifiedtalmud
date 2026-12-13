import VerifiedTalmud.Catalog

namespace Talmud.HoneyCompensation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:4:1.
MODELING: The ordinary wine-for-honey rescue gives wages unless compensation for the lost wine was expressly stipulated. Compare these awards as alternatives without adding them together. -/

def honeyCompensation (wage : Nat) (wine : Nat) (award : Nat) (contract : Prop) := (contract → award=wine) ∧ (¬contract → award=wage)

theorem criterion (wage : Nat) (wine : Nat) (award : Nat) (contract : Prop) (h : honeyCompensation wage wine award contract) : wage<award ↔ contract ∧ wage<wine := by
  unfold honeyCompensation at *
  by_cases cs : contract <;> grind

theorem consequence (wage : Nat) (wine : Nat) (award : Nat) : honeyCompensation wage wine award True ∧ honeyCompensation wage wine award False ↔ award=wage ∧ wage=wine := by
  unfold honeyCompensation at *
  grind

end Talmud.HoneyCompensation
