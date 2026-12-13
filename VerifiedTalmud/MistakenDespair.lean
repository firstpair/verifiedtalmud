import VerifiedTalmud.Catalog

namespace Talmud.MistakenDespair
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:8:2.
MODELING: For title to the bull after disproof of testimony, compare effective abandonment with Reish Lakish’s mistaken abandonment objection. Model a new claimant’s acquisition with no other transfer. -/

def mistakenDespair (p : Person) (first : Prop) (abandoned : Prop) (mistaken : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (first ∧ abandoned)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (first ∧ abandoned ∧ ¬mistaken))

theorem contrast (first : Prop) (abandoned : Prop) (mistaken : Prop) : mistakenDespair «rabbi-yochanan-b-napacha» first abandoned mistaken ∧ ¬mistakenDespair «rabbi-shimon-b-lakish» first abandoned mistaken ↔ first ∧ abandoned ∧ mistaken := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold mistakenDespair; grind

theorem intersection (first : Prop) (abandoned : Prop) (mistaken : Prop) : ¬first → ¬mistakenDespair «rabbi-yochanan-b-napacha» first abandoned mistaken ∧ ¬mistakenDespair «rabbi-shimon-b-lakish» first abandoned mistaken := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold mistakenDespair; grind

end Talmud.MistakenDespair
