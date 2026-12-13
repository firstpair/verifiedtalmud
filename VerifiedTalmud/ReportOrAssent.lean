import VerifiedTalmud.Catalog

namespace Talmud.ReportOrAssent
open Catalog

/- SOURCE: Avodah Zarah 67b:3.
MODELING: Test Abaye's objection to inferring unanimity from a report of the permissive view. Others stands for agreement among the remaining authorities. No dissent is attributed as fact. -/

def record (p : Person) (reports : Prop) := p=«rabbi-shimon-b-lakish» ∧ reports

def consensus (assents : Prop) (others : Prop) := others ∧ assents

def gap (p : Person) (reports : Prop) (assents : Prop) (others : Prop) := p=abaye ∧ others ∧ reports ∧ ¬assents

theorem missingLink (reports : Prop) (assents : Prop) (others : Prop) : record «rabbi-shimon-b-lakish» reports → others → (¬consensus assents others ↔ gap abaye reports assents others) := by
  unfold record consensus gap at *
  grind

theorem compatibleReadings (reports : Prop) : record «rabbi-shimon-b-lakish» reports → consensus True True ∧ ¬consensus False True ∧ gap abaye reports False True := by
  unfold record consensus gap at *
  grind

end Talmud.ReportOrAssent
