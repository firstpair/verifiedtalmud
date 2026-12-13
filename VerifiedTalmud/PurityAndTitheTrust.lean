import VerifiedTalmud.Catalog

namespace Talmud.PurityAndTitheTrust
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:3:3.
MODELING: Separate trust for purity from trust for tithes. Eats and serves mean suspicion of doing so improperly. Compare the accounts only in the purity setting; the trust implication is one-way. -/

def jonah (p : Person) (eats : Prop) (serves : Prop) := p=«rabbi-yonah» ∧ ¬eats ∧ ¬serves

def other (eats : Prop) (serves : Prop) := eats ∧ ¬serves

def transfer (purity : Prop) (tithe : Prop) := purity → tithe

theorem sharedConclusion (eats : Prop) (serves : Prop) : jonah «rabbi-yonah» eats serves ∨ other eats serves ↔ ¬serves := by
  unfold jonah other at *
  grind

theorem noReverseInference (purity : Prop) (tithe : Prop) (eats : Prop) (serves : Prop) : tithe → ¬purity → ¬serves → transfer purity tithe ∧ (jonah «rabbi-yonah» eats serves ↔ ¬other eats serves) := by
  unfold jonah other transfer at *
  grind

end Talmud.PurityAndTitheTrust
