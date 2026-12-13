import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:7:1-2. The mishna withholds a find for missing signs or a fraudulent claim even with identifying signs.
MODEL: Assess the two bars on otherwise sufficient claims. The Gemara explains why signs alone need not establish honesty.
-/
namespace Talmud.FraudulentMarks
open Catalog

def clearClaim (marks fraud : Prop) := marks ∧ ¬fraud

theorem criterion (m f : Prop) :
    (m ∧ ¬clearClaim m f) ↔ m ∧ f := by
  simp [clearClaim] at * <;> grind

theorem boundary (m f : Prop) (n : ¬clearClaim m f) :
    (clearClaim True f ∨ clearClaim m False) ↔ (m ↔ f) := by
  simp [clearClaim] at * <;> grind

end Talmud.FraudulentMarks
