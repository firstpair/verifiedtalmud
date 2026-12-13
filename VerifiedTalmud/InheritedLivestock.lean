import VerifiedTalmud.Catalog

namespace Talmud.InheritedLivestock
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:4:9.
MODELING: Test the same-kind partition against the two classifications. Use the cited purchase exemption as a sufficient ground only and do not identify purchase as the only possible exemption. -/

def elazar (p : Person) (sameKind : Prop) (purchased : Prop) := p=«rabbi-elazar-b-pedat» ∧ (purchased ↔ ¬sameKind)

def yohanan (p : Person) (purchased : Prop) := p=«rabbi-yochanan-b-napacha» ∧ purchased

def rule (purchased : Prop) (exempt : Prop) := purchased → exempt

theorem sourceOfDifference (sameKind : Prop) (purchased : Prop) : elazar «rabbi-elazar-b-pedat» sameKind purchased → (yohanan «rabbi-yochanan-b-napacha» purchased ↔ ¬sameKind) := by
  unfold elazar yohanan at *
  grind

theorem unresolvedExemption (sameKind : Prop) (purchased : Prop) (exempt : Prop) : sameKind → (yohanan «rabbi-yochanan-b-napacha» purchased → rule purchased exempt → exempt) ∧ elazar «rabbi-elazar-b-pedat» sameKind False ∧ rule False False ∧ rule False True := by
  unfold elazar yohanan rule at *
  grind

end Talmud.InheritedLivestock
