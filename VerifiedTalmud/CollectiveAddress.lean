import VerifiedTalmud.Catalog

namespace Talmud.CollectiveAddress
open Catalog

/- SOURCE: Bava Kamma 92a:17–18.
MODELING: Use the English explanation of Rava’s proof concerning Moses. Inclusion in the collective rebuke is distinguished from individual fault. -/

def caseFact (p : Person) (included : Prop) (fault : Prop) := p=«moses» ∧ included ∧ ¬fault

def groupRebuke (included : Prop) (others : Prop) := others → included

theorem invalidPersonalInference (included : Prop) (fault : Prop) : caseFact «moses» included fault → ¬(included → fault) := by
  unfold caseFact at *
  grind

theorem collectiveInterpretation (included : Prop) (fault : Prop) (others : Prop) : caseFact «moses» included fault → others → groupRebuke included others ∧ ¬(others → fault) := by
  unfold caseFact groupRebuke at *
  grind

end Talmud.CollectiveAddress
