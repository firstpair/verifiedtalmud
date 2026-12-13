import VerifiedTalmud.Catalog

namespace Talmud.ClaimObjection
open Catalog

/- SOURCE: Bava Batra 33b:2–3.
MODELING: Track only the credibility argument given a viable alternative. The witnesses here contradict the actual ancestral claim. -/

def credit (p : Person) alternative (witnesses : Prop) :=
 (p=«rav-chisda» ∧ (alternative)) ∨ (p=abaye ∧ (alternative ∧ ¬witnesses))

theorem contrast alternative (witnesses : Prop) : credit «rav-chisda» alternative witnesses ∧ ¬credit abaye alternative witnesses ↔ alternative ∧ witnesses := by
  have ne : «rav-chisda» ≠ abaye := by decide
  unfold credit; grind

theorem intersection alternative (witnesses : Prop) : (credit «rav-chisda» alternative witnesses ↔ credit abaye alternative witnesses) ↔ ¬alternative ∨ ¬witnesses := by
  have ne : «rav-chisda» ≠ abaye := by decide
  unfold credit; grind

end Talmud.ClaimObjection
