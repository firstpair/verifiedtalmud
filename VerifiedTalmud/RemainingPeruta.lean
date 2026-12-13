import VerifiedTalmud.Catalog

namespace Talmud.RemainingPeruta
open Catalog

/- SOURCE: Kiddushin 19a:11–12.
MODELING: Represent Yose son of Judah’s remaining work interval and Nahman bar Isaac’s independent redemption explanation. WorkTime is positive time for one peruta. -/

def timing (p : Person) (available : Nat) (workTime : Nat) := p=«rabbi-yose-b-yehudah» ∧ workTime≤available

def explanation (p : Person) (available : Nat) (workTime : Nat) (original : Prop) := p=«rav-nahman-b-yitzhak» ∧ (original → workTime≤available)

theorem alternativePremise (available : Nat) (workTime : Nat) : timing «rabbi-yose-b-yehudah» available workTime → explanation «rav-nahman-b-yitzhak» available workTime True ∧ explanation «rav-nahman-b-yitzhak» available workTime False := by
  unfold timing explanation at *
  grind

theorem lastOpportunity (available : Nat) (workTime : Nat) (spent : Nat) : 0<workTime → timing «rabbi-yose-b-yehudah» available workTime → (¬timing «rabbi-yose-b-yehudah» (available-spent) workTime ↔ available-workTime<spent) := by
  unfold timing at *
  grind

end Talmud.RemainingPeruta
