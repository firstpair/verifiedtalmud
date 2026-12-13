import VerifiedTalmud.Catalog

namespace Talmud.MajorityScopeReply
open Catalog

/- SOURCE: Bava Kamma 10b:10–12.
MODELING: Model the two editorial filters offered for the baraita. The final qualification distinguishes adopting a majority view against an individual from the reverse. No substantive case ruling inferred. -/

def subjectFilter (civil : Prop) := civil

def uncontested (disputed : Prop) := ¬disputed

def qualified (disputed : Prop) (majority : Prop) := ¬disputed ∨ majority

theorem effectOfQualification (disputed : Prop) (majority : Prop) : qualified disputed majority ∧ ¬uncontested disputed ↔ disputed ∧ majority := by
  unfold uncontested qualified at *
  grind

theorem independentExclusions (civil : Prop) (disputed : Prop) (majority : Prop) : ¬subjectFilter civil ∧ ¬qualified disputed majority ↔ ¬civil ∧ disputed ∧ ¬majority := by
  unfold subjectFilter qualified at *
  grind

end Talmud.MajorityScopeReply
