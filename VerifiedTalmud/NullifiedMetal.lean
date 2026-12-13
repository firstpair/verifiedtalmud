import VerifiedTalmud.Catalog

namespace Talmud.NullifiedMetal
open Catalog

/- SOURCE: Avodah Zarah 52a:10.
MODELING: Shmuel reconciles the two scriptural clauses by opposite designations. Test the two exclusive readings of the same action. -/

def nullifiedMetal (p : Person) (forWorship : Prop) (take : Prop) := p=«shmuel-(amora)» ∧ ((forWorship → ¬take) ∧ (¬forWorship → take))

theorem criterion (forWorship : Prop) (take : Prop) (h : nullifiedMetal «shmuel-(amora)» forWorship take) : forWorship ↔ ¬take := by
  unfold nullifiedMetal at *
  grind

theorem consequence (take : Prop) : ¬(nullifiedMetal «shmuel-(amora)» True take ∧ nullifiedMetal «shmuel-(amora)» False take) := by
  unfold nullifiedMetal at *
  grind

end Talmud.NullifiedMetal
