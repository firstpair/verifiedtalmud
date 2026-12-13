import VerifiedTalmud.Catalog
/-! Yevamot 64b:18. DISPUTE: second versus third occurrence in the
marriage baraita. MODEL: index by completed previous marriages described
in this paragraph. Do not transfer the attribution to other cases. -/
namespace Talmud.ThirdMarriage
open Catalog

def stop (speaker : Person) (prior : Nat) :=
  (speaker = «rabi» ∧ 2 ≤ prior) ∨ (speaker = «rabban-shimon-b-gamliel-(ii)» ∧ 3 ≤ prior)

theorem early (n : Nat) : stop «rabi» n ↔ 2 ≤ n := by
  have h : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [stop,h]

theorem late (n : Nat) : stop «rabban-shimon-b-gamliel-(ii)» n ↔ 3 ≤ n := by
  have h : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  simp [stop,h]

theorem difference (n : Nat) : (stop «rabi» n ∧ ¬stop «rabban-shimon-b-gamliel-(ii)» n) ↔ n = 2 := by
  rw [early,late]
  omega

theorem implication (n : Nat) (h : stop «rabban-shimon-b-gamliel-(ii)» n) : stop «rabi» n := by
  rw [early]
  rw [late] at h
  omega

theorem fourth : stop «rabi» 3 ∧ stop «rabban-shimon-b-gamliel-(ii)» 3 := by rw [early,late]; decide

end Talmud.ThirdMarriage
