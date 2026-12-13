import VerifiedTalmud.Catalog

namespace Talmud.PresenceLoan
open Catalog

/- SOURCE: Bava Metzia 95b:6–8.
MODELING: Test Rava’s proposed inference from another place to different work. Keep service at the outset fixed. Model the reply by allowing coordinated work from different locations. -/

def inference (p : Person) (apart same : Prop) := p=rava ∧ (apart → ¬same)

theorem failCase (a s : Prop) : ¬inference rava a s ↔ a ∧ s := by
  unfold inference at *
  grind

theorem undetermined : ¬∃ g : Prop → Prop, ∀ s, g True ↔ inference rava True s := by
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold inference at a b; grind

end Talmud.PresenceLoan
