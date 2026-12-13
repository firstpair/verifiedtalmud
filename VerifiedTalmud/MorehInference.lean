import VerifiedTalmud.Catalog
/-! SOURCE Sotah 33b:5–6. MODELING A verbal analogy transfers location from the Abraham passage. Separate agreement on the location from agreement on how to derive it. -/
namespace Talmud.MorehInference
open Catalog

def parallel (p : Person) (a b : Nat) := p = «rabbi-elazar-b-yose» ∧ a = b
def earlier (p : Person) (a shechem : Nat) := p = «abraham» ∧ a = shechem
theorem transfer (a b s : Nat) (h : earlier «abraham» a s) (k : parallel «rabbi-elazar-b-yose» a b) : b = s :=
  k.2.symm.trans h.2
theorem necessary (a b : Nat) : parallel «rabbi-elazar-b-yose» a b ↔ ∀ s, earlier «abraham» a s → b = s := by
  constructor
  · exact fun k s h => transfer a b s h k
  · exact fun h => ⟨rfl,(h a ⟨rfl,rfl⟩).symm⟩
theorem withoutLink : ∃ a b s, earlier «abraham» a s ∧ b ≠ s :=
  ⟨0,1,0,⟨rfl,rfl⟩,by decide⟩

end Talmud.MorehInference
