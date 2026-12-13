import VerifiedTalmud.Catalog
/-! 95b:5. Treat a sale of part of the property as removing that amount from what the first beneficiary leaves. -/
namespace Talmud.SuccessiveBeneficiaries
open Catalog

def second (p : Person) (estate sold : Nat) :=
  if p = «rabi» then estate else estate-sold
theorem gap (e s : Nat) (h : s ≤ e) : second «rabi» e s = second «rabban-shimon-b-gamliel-(ii)» e s + s := by
  have k : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  simp [second,k]; omega
theorem agreement (e s : Nat) (h : s ≤ e) :
    second «rabi» e s = second «rabban-shimon-b-gamliel-(ii)» e s ↔ s = 0 := by
  have := gap e s h; omega
theorem depleted (e s : Nat) (h : s ≤ e) :
    (second «rabban-shimon-b-gamliel-(ii)» e s = 0 ∧ 0 < second «rabi» e s) ↔ s = e ∧ 0 < e := by
  have k : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  simp [second,k]; omega

end Talmud.SuccessiveBeneficiaries
