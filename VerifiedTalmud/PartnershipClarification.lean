import VerifiedTalmud.Catalog
/-! 47b:1–2. DISPUTE Status of the two partners’ portions after division in the argument as presented. -/
namespace Talmud.PartnershipClarification
open Catalog

inductive Status where | mixed | obligated | exempt deriving DecidableEq
def share (p : Person) (israel : Bool) : Status :=
  if p = «rabi» then .mixed else if israel then .obligated else .exempt

theorem identify (a b : Bool) :
    share «rabi» a = share «rabi» b ∧ (share «rabban-shimon-b-gamliel-(ii)» a = share «rabban-shimon-b-gamliel-(ii)» b ↔ a = b) := by
  cases a <;> cases b <;> decide

theorem separated (a b : Bool) : share «rabi» a ≠ share «rabban-shimon-b-gamliel-(ii)» b := by
  cases a <;> cases b <;> decide

end Talmud.PartnershipClarification
