import VerifiedTalmud.Catalog

namespace Talmud.JointReaping
open Catalog

/- SOURCE: Keritot 15a:19–27.
MODELING: Rabba and Rav Yosef read Rabbi Eliezer on two acts of one kind during one lapse. The joint reply by Mar and Rav Nehumi concerns the two simultaneous examples. Do not infer a rule for mixed cases. -/

def two (p : Person) (separate combinable : Prop) :=
 separate ∧ (p=«rabbah-b-nachmani» ∨ ¬combinable)
def reply (p : Person) (separate bothDistinct : Prop) :=
 p=«rav-nehumi-bar-zekharya» ∧ (separate ∨ bothDistinct)

theorem gap (s c : Prop) : two «rabbah-b-nachmani» s c ∧ ¬two «rav-yosef-b-chiyya» s c ↔ s ∧ c := by
  have h : «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» := by decide
  unfold two; grind

theorem different (s c : Prop) : ¬(two «rabbah-b-nachmani» s c ∧ ¬reply «rav-nehumi-bar-zekharya» s False) := by
  unfold two reply at *
  grind

end Talmud.JointReaping
