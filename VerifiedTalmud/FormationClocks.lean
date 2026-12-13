import VerifiedTalmud.Catalog

namespace Talmud.FormationClocks
open Catalog

/- SOURCE: Bekhorot 21b:5.
MODELING: Separate the human forty-day datum from Zeiri’s thirty-day reception interval. The reply leaves animal formation time open. Work with positive candidate durations. -/

def dataFit (p q : Person) (human reception animal : Nat) :=
 p=«rav-chisda» ∧ q=«zeiri» ∧ human=40 ∧ 30≤reception ∧ 0<animal

theorem bound (h r a : Nat) (k : dataFit «rav-chisda» «zeiri» h r a) : h-r≤10 := by
  unfold dataFit at *
  grind

theorem openQuestion (h r a : Nat) (k : dataFit «rav-chisda» «zeiri» h r a) : dataFit «rav-chisda» «zeiri» h r (a+1) := by
  unfold dataFit at *
  grind

end Talmud.FormationClocks
