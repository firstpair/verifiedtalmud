import VerifiedTalmud.Catalog

namespace Talmud.CourtyardSupper
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:8:9.
MODELING: Shmuel permits the stated first Sabbath case when the courtyard meal started in daylight. Test the suggested extra requirements of an existing eruv or prior intention. -/

def meal (p : Person) (start : Nat) (nightfall : Nat) := p=«shmuel-(amora)» ∧ start<nightfall

def strict (start : Nat) (nightfall : Nat) (eruv : Prop) (intent : Prop) := start<nightfall ∧ (eruv ∨ intent)

theorem missingFormalities (start : Nat) (nightfall : Nat) (eruv : Prop) (intent : Prop) : meal «shmuel-(amora)» start nightfall ∧ ¬strict start nightfall eruv intent ↔ start<nightfall ∧ ¬eruv ∧ ¬intent := by
  unfold meal strict at *
  grind

theorem lastEligibleStart (start : Nat) (nightfall : Nat) : meal «shmuel-(amora)» start nightfall ∧ ¬meal «shmuel-(amora)» (start+1) nightfall ↔ start+1=nightfall := by
  unfold meal at *
  grind

end Talmud.CourtyardSupper
