import VerifiedTalmud.Catalog
/-! 81a:3–4. REPORT Judah’s account of the dispute about blood, before the qualification concerning other transmitters. -/
namespace Talmud.MixtureDispute
open Catalog

inductive Mix where | sinBurnt | disqualified | blemished deriving DecidableEq
def offer (p : Option Person) (m : Mix) := m = .sinBurnt ∨ (m = .blemished ∧ p = some «rabbi-eliezer-b-hyrcanus»)

theorem split (m : Mix) : (offer (some «rabbi-eliezer-b-hyrcanus») m ∧ ¬offer none m) ↔ m = .blemished := by
  cases m <;> simp [offer]

theorem twoAgreements (m : Mix) :
    (offer (some «rabbi-eliezer-b-hyrcanus») m ↔ offer none m) ↔ m = .sinBurnt ∨ m = .disqualified := by
  cases m <;> simp [offer]

end Talmud.MixtureDispute
