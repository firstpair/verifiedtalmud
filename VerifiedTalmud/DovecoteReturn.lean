import VerifiedTalmud.Catalog

namespace Talmud.DovecoteReturn
open Catalog

/- SOURCE: Beitzah 9b:1–2.
MODELING: Apply Judah’s ladder restriction to Shimon ben Elazar’s report that the schools differ on return only. Test whether both stages of a requested trip have joint approval. -/

def agreed (p : Person) (dovecote : Prop) (back : Prop) := p=«rabbi-shimon-b-elazar» ∧ (dovecote ∧ ¬back)

theorem criterion (dovecote : Prop) (back : Prop) : agreed «rabbi-shimon-b-elazar» dovecote False ∧ ¬agreed «rabbi-shimon-b-elazar» dovecote back ↔ dovecote ∧ back := by
  unfold agreed at *
  grind

theorem consequence (dovecote : Prop) (back : Prop) (h : ¬back) : ¬agreed «rabbi-shimon-b-elazar» dovecote back ↔ ¬dovecote := by
  unfold agreed at *
  grind

end Talmud.DovecoteReturn
