import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Megillah 2:7:4. DISPUTE The second reconstruction permits two independent questions about the omer, daylight cutting and grain from storage. MODELING Count disputed issues, leaving an unposed question out. -/
namespace Talmud.HarvestAxes
open Catalog

def issues (p : Person) (storageSeparate : Bool) (n : Nat) :=
  p = «rabbi-elazar-b-shimon» ∧ n = 1 + (if storageSeparate then 1 else 0)
theorem recover (b : Bool) (n : Nat) (h : issues «rabbi-elazar-b-shimon» b n) :
    (n = 2 ↔ b = true) ∧ (n = 1 ↔ b = false) := by
  cases b <;> simp_all [issues]
def second (p : Person) (day stored : Prop) := p = «rabbi-elazar-b-shimon» ∧ ¬day ∧ ¬stored
theorem stronger (d s : Prop) (h : second «rabbi-elazar-b-shimon» d s) : ¬ d := h.2.1
theorem noInference : ∃ d s : Prop, ¬ d ∧ ¬ second «rabbi-elazar-b-shimon» d s :=
  ⟨False,True,id,fun h => h.2.2 trivial⟩

end Talmud.HarvestAxes
