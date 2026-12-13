import VerifiedTalmud.Catalog

namespace Talmud.TamarPromise
open Catalog

/- SOURCE: Sotah 10b:3.
MODELING: Yonatan’s joint promise in the Tamar exposition. Use separate royal and prophetic consequences, with no exclusivity assumption. -/

def claim (p : Person) (modest : Prop) (royal : Prop) (prophetic : Prop) := p=«rabbi-yonatan» ∧ (modest → royal ∧ prophetic)

theorem partialDescent (modest : Prop) (royal : Prop) (prophetic : Prop) : royal → ¬prophetic → (claim «rabbi-yonatan» modest royal prophetic ↔ ¬modest) := by
  unfold claim at *
  grind

theorem evidenceDirection (royal : Prop) (prophetic : Prop) : royal → prophetic → claim «rabbi-yonatan» False royal prophetic ∧ claim «rabbi-yonatan» True royal prophetic := by
  unfold claim at *
  grind

end Talmud.TamarPromise
