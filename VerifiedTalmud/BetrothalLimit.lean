import VerifiedTalmud.Catalog

namespace Talmud.BetrothalLimit
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:6:4.
MODELING: Use the closing explanation of Eliezer through the House of Shammai requirement. Model successive exclusive stages. Do not decide the earlier co-wife analogy. -/

def gate (p : Person) (engaged : Prop) (repudiates : Prop) := p=Person.eliezer ∧ (repudiates → engaged)

def stages (engaged : Prop) (married : Prop) := engaged ↔ ¬married

theorem marriageExcludesTheRoute (engaged : Prop) (married : Prop) (repudiates : Prop) : gate Person.eliezer engaged repudiates → stages engaged married → married → ¬repudiates := by
  unfold gate stages at *
  grind

theorem necessityWithoutSufficiency (engaged : Prop) (married : Prop) : stages engaged married → ¬married → gate Person.eliezer engaged False ∧ gate Person.eliezer engaged True := by
  unfold gate stages at *
  grind

end Talmud.BetrothalLimit
