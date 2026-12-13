import VerifiedTalmud.Catalog

namespace Talmud.VowPast
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:7:1–2.
MODELING: Follow the Hebrew past and future examples, despite the English repetition of the sun clause. Test temporal restrictions on the participle against the proof texts cited for Meir and for the sages, independently of the scope of a vow. -/

def examples (p : Person) (past future : Prop) :=
 (p=«rabbi-meir» → past) ∧ future

theorem both (a b : Prop) (h : examples «rabbi-meir» a b) : ¬((a ∧ ¬b) ∨ (b ∧ ¬a)) := by
  unfold examples at *
  grind

theorem pastNeeded (a b : Prop) : (a ∨ b) ∧ ¬examples «rabbi-meir» a b ↔ (a ↔ ¬b) := by
  unfold examples at *
  grind

end Talmud.VowPast
