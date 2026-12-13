import VerifiedTalmud.Catalog

namespace Talmud.TableParables
open Catalog

/- SOURCE: Yevamot 63b:3.
MODELING: Compare Abaye's and Rava's described examples by their shared table setting and contrasting additional acts. Matching a description is not a general evaluation of a person. -/

def ab (p : Person) (table : Prop) (speech : Prop) := p=abaye ∧ table ∧ speech

def ra (p : Person) (table : Prop) (turns : Prop) := p=rava ∧ table ∧ turns

theorem differenceRequiresSetting (table : Prop) (speech : Prop) (turns : Prop) : ¬(ab abaye table speech ↔ ra rava table turns) ↔ table ∧ ¬(speech ↔ turns) := by
  unfold ab ra at *
  grind

theorem ambiguousObservation (table : Prop) (speech : Prop) (turns : Prop) : table → (¬ab abaye table speech ∧ ¬ra rava table turns ↔ ¬speech ∧ ¬turns) ∧ (ab abaye table speech ∧ ra rava table turns ↔ speech ∧ turns) := by
  unfold ab ra at *
  grind

end Talmud.TableParables
