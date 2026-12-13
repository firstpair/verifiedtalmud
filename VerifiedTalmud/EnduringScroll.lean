import VerifiedTalmud.Catalog

namespace Talmud.EnduringScroll
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:5:4.
MODELING: Use Yohanan's general claim and Lakish's additional permanence claims. Test separately the premise that Esther shares every future property of the Writings as a class. -/

def john (p : Person) (five : Prop) (writings : Prop) := p=«rabbi-yochanan-b-napacha» ∧ five ∧ ¬writings

def lakish (p : Person) (five : Prop) (esther : Prop) (law : Prop) := p=«rabbi-shimon-b-lakish» ∧ five ∧ esther ∧ law

def uniform (writings : Prop) (esther : Prop) := esther → writings

theorem necessaryException (five : Prop) (writings : Prop) (esther : Prop) (law : Prop) : john «rabbi-yochanan-b-napacha» five writings → lakish «rabbi-shimon-b-lakish» five esther law → five ∧ ¬uniform writings esther := by
  unfold john lakish uniform at *
  grind

theorem decisiveIssue (five : Prop) (writings : Prop) (esther : Prop) (law : Prop) : john «rabbi-yochanan-b-napacha» five writings → law → (uniform writings esther ↔ ¬lakish «rabbi-shimon-b-lakish» five esther law) := by
  unfold john lakish uniform at *
  grind

end Talmud.EnduringScroll
