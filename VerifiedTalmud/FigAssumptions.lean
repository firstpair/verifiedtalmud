import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:5. Jeremiah and Zeira each rely on the other. The figs are consumed without tithing.
MODEL: Conditional on consumption. Either person putting the figs in order suffices. In the illustrative decision model each acts exactly when not relying on the other.
-/
namespace Talmud.FigAssumptions
open Catalog

def acts (p : Person) (trustReceiver trustSender : Prop) :=
  if p = «rabbi-yirmeyah» then ¬ trustReceiver else ¬ trustSender

def prepared (a b : Person) (x y : Prop) := acts a x y ∨ acts b x y

theorem failure (x y : Prop) :
    ¬ prepared «rabbi-yirmeyah» «rav-zera» x y ↔ x ∧ y := by
  simp [prepared,acts, «rabbi-yirmeyah», «rav-zera»,not_or]

theorem sharedPolicy (t : Prop) :
    acts «rabbi-yirmeyah» t t ↔ acts «rav-zera» t t := by
  simp [acts]

theorem reliableExpectations (x y : Prop)
    (sender : x → acts «rav-zera» x y) :
    prepared «rabbi-yirmeyah» «rav-zera» x y := by
  simp [acts,prepared, «rabbi-yirmeyah», «rav-zera»] at *
  grind

end Talmud.FigAssumptions
