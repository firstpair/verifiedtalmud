import VerifiedTalmud.Catalog

namespace Talmud.AlsoShimon
open Catalog

/- SOURCE: Gittin 83a:2–3.
MODELING: Ashi’s unresolved reading of also Shimon. Compare permission for Reuven when the addition refers to him or to the wider public. Shimon is included on either reading. -/

def alsoShimon (p : Person) (refersReuven : Prop) (askShimon : Prop) := p=«rav-ashi» ∧ (askShimon ∨ refersReuven)

theorem criterion (askShimon : Prop) : alsoShimon «rav-ashi» True askShimon ∧ alsoShimon «rav-ashi» False askShimon ↔ askShimon := by
  unfold alsoShimon at *
  grind

theorem consequence (askShimon : Prop) : alsoShimon «rav-ashi» True askShimon ∧ ¬alsoShimon «rav-ashi» False askShimon ↔ ¬askShimon := by
  unfold alsoShimon at *
  grind

end Talmud.AlsoShimon
