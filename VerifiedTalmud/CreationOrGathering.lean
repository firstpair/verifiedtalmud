import VerifiedTalmud.Catalog

namespace Talmud.CreationOrGathering
open Catalog

/- SOURCE: Sanhedrin 67b:15–16.
MODELING: Treat these as competing narrative constraints. Eliezer’s lower bound concerns creation, and Pappa denies creation at any size. For comparison a reported appearance has just the two proposed explanations. -/

def threshold (p : Person) (size : Nat) (barley : Nat) (created : Prop) := p=Person.eliezer ∧ (created → barley≤size)

def denial (p : Person) (created : Prop) := p=«rav-pappa» ∧ ¬created

theorem gapInForce (size : Nat) (barley : Nat) (created : Prop) : threshold Person.eliezer size barley created ∧ ¬denial «rav-pappa» created ↔ created ∧ barley≤size := by
  unfold threshold denial at *
  grind

theorem smallAppearances (size : Nat) (barley : Nat) (created : Prop) (assembled : Prop) : size<barley → (threshold Person.eliezer size barley created ∨ denial «rav-pappa» created) → created ∨ assembled → assembled ∧ ¬created := by
  unfold threshold denial at *
  grind

end Talmud.CreationOrGathering
