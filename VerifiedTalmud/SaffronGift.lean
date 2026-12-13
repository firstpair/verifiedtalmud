import VerifiedTalmud.Catalog

namespace Talmud.SaffronGift
open Catalog

/- SOURCE: Gittin 14a:5–8.
MODELING: Assess only acquisition via the specified instruction where the other parties are together. Compare the rejected size exemption with Rav's small saffron case and the large transfer reported through Huna. -/

def three (p : Person) (present : Prop) (ordered : Prop) := p=rav ∧ ordered ∧ present

def hypothesis (small : Prop) (present : Prop) (ordered : Prop) := ordered ∧ (small ∨ present)

theorem valueOfTheSmallerCase (small : Prop) (present : Prop) (ordered : Prop) : hypothesis small present ordered ∧ ¬three rav present ordered ↔ ordered ∧ small ∧ ¬present := by
  unfold three hypothesis at *
  grind

theorem independenceOfSize (present : Prop) (ordered : Prop) : ordered → ((hypothesis True present ordered ↔ hypothesis False present ordered) ↔ three rav present ordered) := by
  unfold three hypothesis at *
  grind

end Talmud.SaffronGift
