import VerifiedTalmud.Catalog

namespace Talmud.DraggedBolt
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:7:2.
MODELING: Use Johanan’s observed example of attachment without suspension. Compare door attachment with the further support requirement without resolving the attribution of the latter. -/

def exampleCase (p : Person) (tied : Prop) (hanging : Prop) := p=«rabbi-yochanan-b-napacha» ∧ tied ∧ ¬hanging

def doorRule (tied : Prop) (door : Prop) := tied ∧ door

def support (tied : Prop) (strong : Prop) (door : Prop) := tied ∧ door ∧ strong

theorem whatTheExampleLeavesOpen (tied : Prop) (hanging : Prop) (strong : Prop) (door : Prop) : exampleCase «rabbi-yochanan-b-napacha» tied hanging → (doorRule tied door ∧ ¬support tied strong door ↔ door ∧ ¬strong) := by
  unfold exampleCase doorRule support at *
  grind

theorem suspensionUnnecessary (tied : Prop) (hanging : Prop) (strong : Prop) (door : Prop) : exampleCase «rabbi-yochanan-b-napacha» tied hanging → door → strong → doorRule tied door ∧ support tied strong door ∧ ¬hanging := by
  unfold exampleCase doorRule support at *
  grind

end Talmud.DraggedBolt
