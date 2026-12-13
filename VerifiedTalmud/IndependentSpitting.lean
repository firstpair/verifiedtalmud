import VerifiedTalmud.Catalog

namespace Talmud.IndependentSpitting
open Catalog

/- SOURCE: Yevamot 104b:9–12.
MODELING: Test the proposed attribution to Akiva. The inference from nonessential spitting to absence of an independent bar is a further premise of the challenge. -/

def position (p : Person) (essential : Prop) := p=Person.akiva ∧ ¬essential

def message (barred : Prop) (finish : Prop) := finish ∧ barred

def bridge (essential : Prop) (barred : Prop) := barred → essential

theorem attributionHurdle (essential : Prop) (barred : Prop) (finish : Prop) : position Person.akiva essential → message barred finish → ¬bridge essential barred := by
  unfold position message bridge at *
  grind

theorem missingStep (essential : Prop) (finish : Prop) : position Person.akiva essential → finish → message True finish ∧ ¬message False finish := by
  unfold position message at *
  grind

end Talmud.IndependentSpitting
