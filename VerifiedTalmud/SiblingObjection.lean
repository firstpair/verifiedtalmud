import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 114b:2. Aḥadvoi's horse and mule example and the paternal distinction in :3.
MODEL: Test universal sibling-to-mother transfer with and without excluding independent paternal grounds.
-/
namespace Talmud.SiblingObjection
open Catalog

def objection (v : Person) (sib parent paternal : Prop) :=
  v = «rav-achadvoi-b-ami» ∧ sib ∧ ¬parent ∧ paternal

theorem criterion (s m p : Prop) (h : objection «rav-achadvoi-b-ami» s m p) (domain : Prop) :
    (domain → s → m) ↔ ¬domain := by
  unfold objection at h; grind

theorem survives (s m p : Prop) (h : objection «rav-achadvoi-b-ami» s m p) :
    (¬p → s → m) ∧ ¬(s → m) := by
  unfold objection at h; grind

end Talmud.SiblingObjection
