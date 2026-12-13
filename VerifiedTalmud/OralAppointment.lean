import VerifiedTalmud.Catalog

namespace Talmud.OralAppointment
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:10:9.
MODELING: Zeira extends oral appointment by analogy. Model the further Mishnah precedent as independent support, without treating either premise as necessary. -/

def inference (p : Person) (priest : Prop) (analogy : Prop) (elders : Prop) := p=«rav-zera» ∧ (priest ∧ analogy → elders)

def support (elders : Prop) (precedent : Prop) := precedent → elders

theorem doubleRejection (priest : Prop) (analogy : Prop) (elders : Prop) (precedent : Prop) : inference «rav-zera» priest analogy elders → support elders precedent → ¬elders → ¬precedent ∧ (¬priest ∨ ¬analogy) := by
  unfold inference support at *
  grind

theorem noAnalogyNeeded (priest : Prop) (analogy : Prop) (elders : Prop) (precedent : Prop) : precedent → support elders precedent → elders ∧ inference «rav-zera» priest analogy elders := by
  unfold inference support at *
  grind

end Talmud.OralAppointment
