import VerifiedTalmud.Catalog
/-! 75b:11–15. Separate the scope attributed to Shimon Shezuri from the decision to follow him. Generation zero denotes the original animal. Track only the three subjects contrasted by Rav Ashi’s reply. -/
namespace Talmud.ShezuriScope
open Catalog

inductive Topic where | animal | danger | tithe deriving DecidableEq
open Topic
def follows (who : Person) (t : Topic) := who = «rabbi-yonatan» ∧ t ≠ animal
def scope (who : Person) (n : Nat) := who = «rabbi-shimon-shezuri» ∨ (who = «rabbi-yochanan-b-napacha» ∧ n = 0)

theorem disagreement (n : Nat) :
    scope «rabbi-shimon-shezuri» n ∧ ¬ scope «rabbi-yochanan-b-napacha» n ↔ 0 < n := by
  simp [scope,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-shezuri» by decide]
  omega

theorem initial : scope «rabbi-yochanan-b-napacha» 0 ∧ scope «rabbi-shimon-shezuri» 0 ∧ ¬ follows «rabbi-yonatan» animal := by
  simp [scope,follows]

theorem restricted (t : Topic) :
    follows «rabbi-yonatan» t ↔ t = danger ∨ t = tithe := by
  cases t <;> unfold follows <;> decide

end Talmud.ShezuriScope
