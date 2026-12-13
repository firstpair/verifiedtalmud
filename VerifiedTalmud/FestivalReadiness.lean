import VerifiedTalmud.Catalog
/-! Jerusalem Beitzah 3:4:1. In the case of a firstborn
animal in a pit, distinguish Rabbi Judah’s inspection from Rabbi
Shimon’s necessary condition. Model his condition as a veto, not a permit. -/
namespace Talmud.FestivalReadiness
open Catalog

def permission (p : Person) (confirmed : Prop) := p = «rabbi-yehudah-b-ilai» ∧ confirmed
def veto (p : Person) (prior : Prop) := p = «shimon-bar-yochai» ∧ ¬prior
theorem separation (c b : Prop) : permission «rabbi-yehudah-b-ilai» c ∧ veto «shimon-bar-yochai» b ↔ c ∧ ¬b := by
  simp [permission,veto]
theorem necessary (c b : Prop) : permission «rabbi-yehudah-b-ilai» c ∧ ¬veto «shimon-bar-yochai» b ↔ c ∧ b := by
  simp [permission,veto]
theorem notEnough : ¬∀ c b, ¬veto «shimon-bar-yochai» b → permission «rabbi-yehudah-b-ilai» c := by
  intro h
  exact (h False True (by simp [veto])).2
theorem noInference : ¬∀ c b, permission «rabbi-yehudah-b-ilai» c → ¬veto «shimon-bar-yochai» b := by
  intro h
  exact h True False ⟨rfl,trivial⟩ ⟨rfl,id⟩

end Talmud.FestivalReadiness
