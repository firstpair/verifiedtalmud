import VerifiedTalmud.Catalog

namespace Talmud.OrchardAnalogyFailure
open Catalog

/- SOURCE: Yevamot 21a:11.
MODELING: Use Rav Ashi's orchard analogy. The reply challenges treating absence of an outer boundary as protecting nothing in the orchard, since what lies ahead remains guarded. -/

def orchard (p : Person) (outer : Prop) (front : Prop) (back : Prop) := p=«rav-ashi» ∧ (outer → front ∧ back) ∧ (¬outer → front ∧ ¬back)

def totalGuard (front : Prop) (back : Prop) (guarded : Prop) := guarded ↔ front ∧ back

def anyGuard (front : Prop) (back : Prop) (guarded : Prop) := guarded ↔ front ∨ back

theorem wholeVersusPart (outer : Prop) (front : Prop) (back : Prop) (guarded : Prop) : orchard «rav-ashi» outer front back → totalGuard front back guarded → (guarded ↔ outer) := by
  unfold orchard totalGuard at *
  grind

theorem whyTheAnalogyFails (outer : Prop) (front : Prop) (back : Prop) (guarded : Prop) : orchard «rav-ashi» outer front back → anyGuard front back guarded → guarded ∧ (totalGuard front back guarded ↔ outer) := by
  unfold orchard totalGuard anyGuard at *
  grind

end Talmud.OrchardAnalogyFailure
