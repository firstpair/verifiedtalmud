import VerifiedTalmud.Catalog

namespace Talmud.HarvestAnalogy
open Catalog
set_option autoImplicit false

def comparison (p : Person) (plow harvest omer : Prop) :=
  p = «rava» ∧ ¬plow ∧ (harvest ↔ plow) ∧ omer

theorem excluded (a b c : Prop) (h : comparison «rava» a b c) :
    ¬(b ↔ c) := by unfold comparison at h; grind

theorem without_parallel :
    ∃ plow harvest omer : Prop, ¬plow ∧ omer ∧ (harvest ↔ omer) ∧
    ¬comparison «rava» plow harvest omer := by
  exact ⟨False,True,True,by simp [comparison]⟩

end Talmud.HarvestAnalogy
