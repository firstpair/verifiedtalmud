import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 3:7:3. The anonymous rule distinguishes proper care without witnesses from proper care established by witnesses.
MODEL: Test loss through theft, using witnesses only as evidence of due care.
-/
namespace Talmud.TrusteeOathEvidence
open Catalog

def outcome (care witnesses pay oath : Prop) := (pay ↔ ¬care) ∧ (oath ↔ care ∧ ¬witnesses)

theorem exclusive (c w p o : Prop) (h : outcome c w p o) :
    ¬(p ∧ o) ∧ (¬(p ∨ o) ↔ c ∧ w) := by
  simp [outcome] at * <;> grind

theorem identify (c w a b x y : Prop) (h : outcome c w a b) (k : outcome c (¬w) x y) :
    (a ↔ x) ∧ (¬(b ↔ y) ↔ c) := by
  simp [outcome] at * <;> grind

end Talmud.TrusteeOathEvidence
