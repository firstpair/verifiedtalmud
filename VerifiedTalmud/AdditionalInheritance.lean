import VerifiedTalmud.Catalog

namespace Talmud.AdditionalInheritance
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:11:1–2.
MODELING: Use Immi’s stated incentive as motivation for an accounting test. Hold the ordinary share fixed and assume a sufficient estate. No behavioral claim. -/

def amount (p : Person) (ordinary ketubah : Nat) := if p=«rabbi-ammi» then ordinary+ketubah else ordinary

theorem increment (s k a : Nat) : amount «rabbi-ammi» s (k+a)-amount «rabbi-ammi» s k=a := by
  simp [amount] <;> omega

theorem offset (s k a b : Nat) : amount «rabbi-ammi» (s+a) k=amount «rabbi-ammi» s (k+b) ↔ a=b := by
  simp [amount] <;> omega

end Talmud.AdditionalInheritance
