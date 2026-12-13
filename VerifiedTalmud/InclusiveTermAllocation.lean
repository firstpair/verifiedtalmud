import VerifiedTalmud.Catalog

namespace Talmud.InclusiveTermAllocation
open Catalog

/- SOURCE: Pesachim 43a:20–25.
MODELING: Test the final reading of Rabbi Eliezer's inclusive word by treating the two occurrences as separate interpretive resources. In the second only, extending to women competes with extending to mixtures. This concerns derivations only. -/

def first (p : Person) (inclusive : Prop) (mixBan : Prop) := p=Person.eliezer ∧ (inclusive → mixBan)

def second (mixKaret : Prop) (women : Prop) := women → ¬mixKaret

theorem differentExtensions (inclusive : Prop) (mixBan : Prop) (mixKaret : Prop) (women : Prop) : first Person.eliezer inclusive mixBan → second mixKaret women → inclusive → women → mixBan ∧ ¬mixKaret := by
  unfold first second at *
  grind

theorem costOfParallelism (inclusive : Prop) (mixBan : Prop) (mixKaret : Prop) (women : Prop) : first Person.eliezer inclusive mixBan → second mixKaret women → inclusive → (mixBan → mixKaret) → ¬women := by
  unfold first second at *
  grind

end Talmud.InclusiveTermAllocation
