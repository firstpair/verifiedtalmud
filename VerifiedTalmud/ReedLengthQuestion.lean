import VerifiedTalmud.Catalog

namespace Talmud.ReedLengthQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:5:2.
MODELING: Model Zeira’s unresolved reference point for Yohanan’s pen-length test. Use arbitrary ordered measurements and consider only this size requirement. -/

def nearTest (p : Person) (length : Nat) (nearJoint : Nat) := p=«rabbi-yochanan-b-napacha» ∧ length≥nearJoint

def farTest (length : Nat) (farJoint : Nat) := length≥farJoint

theorem ambiguityInterval (length : Nat) (nearJoint : Nat) (farJoint : Nat) : nearJoint≤farJoint → (¬(nearTest «rabbi-yochanan-b-napacha» length nearJoint ↔ farTest length farJoint) ↔ nearJoint≤length ∧ length<farJoint) := by
  unfold nearTest farTest at *
  grind

theorem minimalDecisiveExtension (length : Nat) (nearJoint farJoint extra : Nat) : nearTest «rabbi-yochanan-b-napacha» length nearJoint → ¬farTest length farJoint → (nearTest «rabbi-yochanan-b-napacha» (length+extra) nearJoint ∧ farTest (length+extra) farJoint ↔ farJoint-length≤extra) := by
  unfold nearTest farTest at *
  grind

end Talmud.ReedLengthQuestion
