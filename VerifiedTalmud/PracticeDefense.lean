import VerifiedTalmud.Catalog

namespace Talmud.PracticeDefense
open Catalog

/- SOURCE: Rosh Hashanah 15b:8–10.
MODELING: Treat the two rejoinders as constraints on accepting a defense. Minority means relying on the minority against the majority, custom a report offered instead of a ruling. No final ruling on the fruit is inferred. -/

def first (minority : Prop) (custom : Prop) (accepted : Prop) := minority → ¬custom → ¬accepted

def reply (custom : Prop) (forbidden : Prop) (accepted : Prop) := forbidden → custom → ¬accepted

theorem blockedAlternatives (minority : Prop) (custom : Prop) (forbidden : Prop) (accepted : Prop) : first minority custom accepted → reply custom forbidden accepted → minority → forbidden → ¬accepted := by
  unfold first reply at *
  grind

theorem costOfDefending (minority : Prop) (custom : Prop) (forbidden : Prop) (accepted : Prop) : first minority custom accepted → reply custom forbidden accepted → minority → accepted → custom ∧ ¬forbidden := by
  unfold first reply at *
  grind

end Talmud.PracticeDefense
