import VerifiedTalmud.Catalog
/-! Jerusalem Peah 7:1:1,3. Model pairs and triples of olives.
The later explanation limits Rabbi Yose’s exception to the period of
scarcity associated with Hadrian. No general economic inference. -/
namespace Talmud.ScarceOlives
open Catalog

def ordinary (n : Nat) (distinct : Prop) := n = 2 ∧ ¬distinct
def limited (p : Person) (scarce : Prop) (n : Nat) (distinct : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ ordinary n distinct ∧ ¬scarce
def era (p : Person) (scarce : Prop) := p = «hadrian» ∧ scarce
theorem lost (n : Nat) (d s : Prop) :
    ordinary n d ∧ ¬limited «rabbi-yose-b-chalafta» s n d ↔ n=2 ∧ ¬d ∧ s := by
  unfold limited ordinary
  grind
theorem earlier (s : Prop) (h : era «hadrian» s) (n : Nat) (d : Prop) :
    ¬limited «rabbi-yose-b-chalafta» s n d := fun a => a.2.2 h.2
theorem change (s : Prop) : limited «rabbi-yose-b-chalafta» s 2 False ↔ ¬s := by simp [limited,ordinary]
theorem triple (s d : Prop) : ¬limited «rabbi-yose-b-chalafta» s 3 d := by simp [limited,ordinary]

end Talmud.ScarceOlives
