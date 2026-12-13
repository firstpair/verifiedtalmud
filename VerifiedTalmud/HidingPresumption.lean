import VerifiedTalmud.Catalog
/-! 4:7:1. Venice supplement. Model only an omitted examination in the eleven days and Meir’s stated exception. Ritual statuses within the text only. -/
namespace Talmud.HidingPresumption
open Catalog

def pureCase (teacher : Option Person) (due concealed : Prop) :=
  ¬ due ∨ teacher = some «rabbi-meir» ∧ concealed

theorem exceptional (d h : Prop) :
    pureCase (some «rabbi-meir») d h ∧ ¬ pureCase none d h ↔ d ∧ h := by
  unfold pureCase
  grind

theorem hiddenStatus (d : Prop) : pureCase (some «rabbi-meir») d True := by
  exact Or.inr ⟨rfl,trivial⟩

end Talmud.HidingPresumption
