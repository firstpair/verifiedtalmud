import VerifiedTalmud.Catalog
import VerifiedTalmud.TenantRotationLimits
/-! 9:7:1–2. For the substitution of barley for wheat compare an unqualified ban with a reading under which the local double-yield case is exceptional. Model only the stated exact double and the contrasted ordinary case. -/
namespace Talmud.DistrictSubstitution
open Catalog

open TenantRotationLimits
def veto (who : Person) (localRule : Bool) (w b : Nat) :=
  who = «rabban-shimon-b-gamliel-(ii)» ∧ (localRule = false ∨ ¬ exceptionCase w b)

theorem difference (w b : Nat) :
    veto «rabban-shimon-b-gamliel-(ii)» false w b ∧ ¬ veto «rabban-shimon-b-gamliel-(ii)» true w b ↔ b = 2*w := by
  simp [veto,exceptionCase]

theorem extension (w b x y : Nat) (h : exceptionCase w b) :
    veto «rabban-shimon-b-gamliel-(ii)» true (w+x) (b+y) ↔ veto «rabban-shimon-b-gamliel-(ii)» true x y := by
  simp [veto,combinedYield w b x y h]

theorem district (n : Nat) (h : 0 < n) :
    ∃ b y, veto «rabban-shimon-b-gamliel-(ii)» true n b ∧ veto «rabban-shimon-b-gamliel-(ii)» true n y ∧ ¬ veto «rabban-shimon-b-gamliel-(ii)» true (n+n) (b+y) := by
  obtain ⟨b,y,total,left,right⟩ := aggregateMisleads n h
  exact ⟨b,y,⟨rfl, Or.inr left⟩,⟨rfl,Or.inr right⟩,by simp [veto,total]⟩

end Talmud.DistrictSubstitution
