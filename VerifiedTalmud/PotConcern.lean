import VerifiedTalmud.Catalog

namespace Talmud.PotConcern
open Catalog

/- SOURCE: Avodah Zarah 12a:1–4.
MODELING: Compare the actual pairs of unraised concerns. True on the stove denotes carrion, false denotes the cooking rule. True at market denotes idolatrous proceeds, false denotes festival trade. This tests the analogy without ruling on the conduct. -/

def parallelRisk (p : Person) (carrion proceeds : Prop) :=
 (p=abaye ∧ carrion ∧ proceeds) ∨ (p=rava ∧ ¬carrion ∧ ¬proceeds)

theorem matchRisk (c p : Prop) : parallelRisk abaye c p ∨ parallelRisk rava c p ↔ (c ↔ p) := by
  have ne : abaye ≠ rava := by decide
  unfold parallelRisk; grind

theorem recover (i j : Person) (c d p : Prop) (h : parallelRisk i c p) (k : parallelRisk j d p) : (c ↔ d) ∧ i=j := by
  unfold parallelRisk at *
  grind

end Talmud.PotConcern
