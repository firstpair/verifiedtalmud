import VerifiedTalmud.Catalog

namespace Talmud.FruitCrossing
open Catalog

/- SOURCE: Yoma 77b:9.
MODELING: Test only scope of the cited support for Rava’s permission. Other purposes and greater depths remain outside this evidence. -/

def covered (p : Person) (depth : Nat) (neck : Nat) (guarding : Prop) := p=rava ∧ guarding ∧ depth≤neck

theorem marginOfSupport (depth : Nat) (neck : Nat) (rise : Nat) (guarding : Prop) : covered rava depth neck guarding → (¬covered rava (depth+rise) neck guarding ↔ neck-depth<rise) := by
  unfold covered at *
  grind

theorem lastDepth (depth : Nat) (neck : Nat) (guarding : Prop) : covered rava depth neck guarding ∧ ¬covered rava (depth+1) neck guarding ↔ guarding ∧ depth=neck := by
  unfold covered at *
  grind

end Talmud.FruitCrossing
