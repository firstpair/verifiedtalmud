import VerifiedTalmud.Catalog

namespace Talmud.ShofarException
open Catalog

/- SOURCE: Chullin 84b:5–8.
MODELING: Yose’s proposed inference moves from lack of definite Sabbath override to lack of doubtful Festival override. Test the Sages’ shofar example only as a logical counterexample. -/

def refutes (p : Person) (sabbath : Prop) (festival : Prop) := p=«rabbi-yose-b-chalafta» ∧ (¬sabbath ∧ festival)

theorem criterion (sabbath : Prop) (festival : Prop) : refutes «rabbi-yose-b-chalafta» sabbath festival ↔ ¬(¬sabbath → ¬festival) := by
  unfold refutes at *
  grind

theorem consequence (sabbath : Prop) (festival : Prop) (domain : Prop) (h : refutes «rabbi-yose-b-chalafta» sabbath festival) : (domain → (¬sabbath → ¬festival)) ↔ ¬domain := by
  unfold refutes at *
  grind

end Talmud.ShofarException
