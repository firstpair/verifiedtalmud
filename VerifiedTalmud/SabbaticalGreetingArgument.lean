import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalGreetingArgument
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:10:4.
MODELING: Compare Hanina bar Pappa's objection to the alternative interpretation offered by Samuel bar Nahman. Treat a shift of referent as removing this particular proof only. -/

def objection (p : Person) (verseTargetsPassers : Prop) (barred : Prop) := p=«rabbi-hanina-b-pappa» ∧ (verseTargetsPassers → barred)

def reply (p : Person) (verseTargetsPassers : Prop) (verseTargetsNations : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ verseTargetsNations ∧ ¬verseTargetsPassers

theorem lostInference (verseTargetsPassers : Prop) (verseTargetsNations : Prop) : reply «rabbi-shmuel-b-nahmani» verseTargetsPassers verseTargetsNations → objection «rabbi-hanina-b-pappa» verseTargetsPassers False ∧ objection «rabbi-hanina-b-pappa» verseTargetsPassers True := by
  unfold objection reply at *
  grind

theorem pointOfContention (verseTargetsPassers : Prop) (barred : Prop) : objection «rabbi-hanina-b-pappa» verseTargetsPassers barred → ¬barred → ¬verseTargetsPassers ∧ ¬reply «rabbi-shmuel-b-nahmani» verseTargetsPassers False := by
  unfold objection reply at *
  grind

end Talmud.SabbaticalGreetingArgument
