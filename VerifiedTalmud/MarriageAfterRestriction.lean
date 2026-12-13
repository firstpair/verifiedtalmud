import VerifiedTalmud.Catalog

namespace Talmud.MarriageAfterRestriction
open Catalog

/- SOURCE: Yevamot 25b:13–14.
MODELING: Rav Ashi invokes the distinction between an initial restriction and forced separation after marriage. Test a proposed transfer between the two. -/

def decision (p : Person) (married : Prop) (separate : Prop) := p=«rav-ashi» ∧ (married → ¬separate)

def transfer (initiallyBarred : Prop) (married : Prop) (separate : Prop) := initiallyBarred ∧ married → separate

theorem counterexampleRequirement (initiallyBarred : Prop) (married : Prop) (separate : Prop) : decision «rav-ashi» married separate → (¬transfer initiallyBarred married separate ↔ initiallyBarred ∧ married) := by
  unfold decision transfer at *
  grind

theorem beforeMarriage (initiallyBarred : Prop) (married : Prop) (separate : Prop) : ¬married → decision «rav-ashi» married separate ∧ transfer initiallyBarred married separate := by
  unfold decision transfer at *
  grind

end Talmud.MarriageAfterRestriction
