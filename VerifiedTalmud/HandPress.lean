import VerifiedTalmud.Catalog

namespace Talmud.HandPress
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:6:1.
MODELING: Compare the two preparatory methods for Sabbatical olives while keeping use of the small press as the common finishing step. The model tracks only the expressly mentioned combinations. -/

def workflow (p : Option Person) (pound grindAtMill small : Prop) :=
  small ∧ (pound ∨ (p=some «shimon-bar-yochai» ∧ grindAtMill))

theorem gap (a b c : Prop) :
    (workflow (some «shimon-bar-yochai») a b c ∧ ¬workflow none a b c) ↔ c ∧ b ∧ ¬a := by
  unfold workflow
  grind

theorem finalStep (a b : Prop) :
    (∀ c, workflow (some «shimon-bar-yochai») a b c → c) ∧
    (workflow (some «shimon-bar-yochai») a b True ↔ a ∨ b) := by
  unfold workflow
  grind

theorem anyPreparation (c : Prop) :
    (∀ a b, a ∨ b → workflow (some «shimon-bar-yochai») a b c) ↔ c := by
  constructor
  · intro h
    exact (h True False (Or.inl trivial)).1
  · unfold workflow
    grind

end Talmud.HandPress
