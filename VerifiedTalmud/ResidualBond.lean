import VerifiedTalmud.Catalog

namespace Talmud.ResidualBond
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:4:1–2.
MODELING: Apply the passage’s two tests. Full acquisition excludes remaining halitzah, no acquisition removes the basis for excluding the sister. Keep the suggested partial analogy provisional. -/

def full (p : Person) (acquires residue : Prop) := p=«rabbi-elazar-b-arakh» ∧ acquires ∧ ¬residue
def binary (p : Person) (acquires residue : Prop) := p=«shimon-bar-yochai» ∧ (acquires ↔ ¬residue)
def reports (p : Person) (exclude residue : Prop) := p=«rabbi-ila-jerusalem» ∧ residue ∧ exclude

theorem conflict (a e r : Prop) (h : reports «rabbi-ila-jerusalem» e r) : ¬full «rabbi-elazar-b-arakh» a r := by
  unfold full reports at *
  grind

theorem both (a e r : Prop) (h : reports «rabbi-ila-jerusalem» e r) (k : e → a) : ¬binary «shimon-bar-yochai» a r := by
  unfold binary reports at *
  grind

end Talmud.ResidualBond
