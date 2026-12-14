import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfPrecedentInterpretation
open Catalog

/- SOURCE: Bava Batra 130b:8–10.
MODELING: Use Ashi's restriction on comparison for this baraita. Passing the restrictions is distinct from affirming an analogical ruling. -/

def screen (p : Person) (practical : Prop) (analogy : Prop) (treifa : Prop) := p=«rav-ashi» ∧ practical ∧ ¬(analogy ∧ treifa)

def blanket (practical : Prop) (analogy : Prop) := practical ∧ ¬analogy

theorem addedScope (practical : Prop) (analogy : Prop) (treifa : Prop) : screen «rav-ashi» practical analogy treifa ∧ ¬blanket practical analogy ↔ practical ∧ analogy ∧ ¬treifa := by
  unfold screen blanket at *
  grind

theorem commonExclusions (practical : Prop) (analogy : Prop) (treifa : Prop) : ¬screen «rav-ashi» practical analogy treifa ∧ ¬blanket practical analogy ↔ ¬practical ∨ analogy ∧ treifa := by
  unfold screen blanket at *
  grind

end Talmud.ScopeOfPrecedentInterpretation
