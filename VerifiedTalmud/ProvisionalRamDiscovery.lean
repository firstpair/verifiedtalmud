import VerifiedTalmud.Catalog
/-! 23b:12–14. STAGES The person learns he did not sin. Separate the pre-slaughter controversy from the later question about blood already collected. -/
namespace Talmud.ProvisionalRamDiscovery
open Catalog

inductive Outcome where | ordinary | awaitBlemish | offer deriving DecidableEq
def before (p : Option Person) : Outcome :=
  if p = some «rabbi-meir» then .ordinary else if p = some «rabbi-eliezer-b-hyrcanus» then .offer else .awaitBlemish

theorem distinct : [before (some «rabbi-meir»),before none,before (some «rabbi-eliezer-b-hyrcanus»)].Nodup := by decide

def edible (p : Option Person) (applied : Bool) := p = some «rabbi-yose-b-chalafta» ∨ applied = true

theorem stage (a : Bool) :
    (edible (some «rabbi-yose-b-chalafta») a ∧ ¬ edible none a) ↔ a = false := by simp [edible]

end Talmud.ProvisionalRamDiscovery
