import VerifiedTalmud.Catalog

namespace Talmud.SeparateDillPlots
open Catalog

/- SOURCE: Niddah 51a:20.
MODELING: Rabbi Akiva and the sages agree on separate provision for the two or three plots of dill or mustard. Count duties rather than crop quantities. Compare pooling into one. -/

def separate (p : Person) (plots : Nat) (obligations : Nat) (pooled : Nat) := p=Person.akiva ∧ (plots=2 ∨ plots=3) ∧ obligations=plots ∧ pooled=1

theorem underprovision (plots : Nat) (obligations : Nat) (pooled : Nat) : separate Person.akiva plots obligations pooled → 1≤obligations-pooled ∧ obligations-pooled≤2 := by
  unfold separate at *
  grind

theorem distinguishingLayouts (plots : Nat) (obligations : Nat) (pooled : Nat) : separate Person.akiva plots obligations pooled → (2*pooled<obligations ↔ plots=3) := by
  unfold separate at *
  grind

end Talmud.SeparateDillPlots
