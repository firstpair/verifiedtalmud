import VerifiedTalmud.Catalog

namespace Talmud.BeanNameInference
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:3:4.
MODELING: Reconstruct Jonah of Bostra's argument from the two names of one bean to shared status and a three-generation requirement. The linguistic bridge is assumed for the argument, not asserted geographically. -/

def analogy (p : Person) (twoNames : Prop) (sameClass : Prop) := p=«rebbi-jonah-from-bostra» ∧ (twoNames → sameClass)

def consequence (sameClass : Prop) (waiting : Prop) := sameClass → waiting

theorem necessaryBridge (twoNames : Prop) (sameClass : Prop) (waiting : Prop) : twoNames → analogy «rebbi-jonah-from-bostra» twoNames sameClass → consequence sameClass waiting → sameClass ∧ waiting := by
  unfold analogy consequence at *
  grind

theorem limitsOfNames (twoNames : Prop) : twoNames → consequence False False ∧ ¬analogy «rebbi-jonah-from-bostra» twoNames False := by
  unfold analogy consequence at *
  grind

end Talmud.BeanNameInference
