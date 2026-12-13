import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 92b:5. The report of Rav Giddel and three readings.
MODEL: literal effectiveness implies effective betrothal. A collateral
consequence is a separate proposition, not effectiveness of the match.
-/
namespace Talmud.MarriageReadings
open Catalog

def objection (reporter : Person) (betrothal marriage : Prop) :=
  reporter = «rav-giddel» ∧ ¬betrothal ∧ (marriage → betrothal)

def word (marriage consequence : Prop) := marriage ∨ consequence

theorem nonliteral (b m c : Prop) (h : objection «rav-giddel» b m) :
    (word m c ↔ c) ∧ ¬m := by
  have n : ¬m := fun t => h.2.1 (h.2.2 t)
  simp [word,n]

theorem emendation (b m : Prop) :
    (objection «rav-giddel» b m ∧ ¬word m False) ↔ ¬b ∧ ¬m := by
  simp [objection,word]
  grind

theorem ambiguous (b m : Prop) (h : objection «rav-giddel» b m) :
    ¬∃ identify : Prop → Prop, ∀ loss decree : Prop,
      (¬(loss ↔ decree)) → (identify (word m (loss ∨ decree)) ↔ loss) := by
  rintro ⟨f,p⟩
  have a := p True False (by simp)
  have z := p False True (by simp)
  have n := (nonliteral b m True h).2
  simp [word,n] at a z
  exact z a

end Talmud.MarriageReadings
