import VerifiedTalmud.Catalog

namespace Talmud.SidonTree
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:10:1.
MODELING: Simeon’s criterion turns on the object of worship. Compare the anonymous criterion of an idol beneath the tree. Joshua’s inspection in Sidon identifies the figure as the exclusive target for this example. -/

def ashera (p : Person) (tree : Prop) := p = «shimon-bar-yochai» ∧ tree
def sidon (judge : Person) (beneath figure tree : Prop) :=
  judge = «rabbi-yehoshua-b-hananyah» ∧ beneath ∧ figure ∧ ¬tree

theorem difference (b f t : Prop) (h : sidon «rabbi-yehoshua-b-hananyah» b f t) :
    b ∧ ¬ashera «shimon-bar-yochai» t := by
  unfold sidon at h
  unfold ashera
  grind

theorem appearance :
    ¬∃ rule : Prop → Prop, ∀ f t, rule (f ∨ t) ↔ ashera «shimon-bar-yochai» t := by
  rintro ⟨r,h⟩
  have x := h True False
  have y := h False True
  simp [ashera] at x y
  contradiction

theorem exclusive (b f t : Prop) (localWorship : f ∨ t)
    (exclusiveTarget : ¬(f ∧ t)) (beneath : b) :
    sidon «rabbi-yehoshua-b-hananyah» b f t ↔ ¬ashera «shimon-bar-yochai» t := by
  unfold sidon ashera
  grind

end Talmud.SidonTree
