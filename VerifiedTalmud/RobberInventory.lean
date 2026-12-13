import VerifiedTalmud.Catalog

namespace Talmud.RobberInventory
open Catalog

/- SOURCE: Bava Kamma 119a:4–5.
MODELING: Take counts as equal units of property. Strict majority means more owned units than others. A minority suffices means any positive owned share, following Shmuel and the reported direction of Rav Yehuda. -/

def majority (p : Person) (own : Nat) (other : Nat) := p=rav ∧ other<own

def minority (p : Person) (own : Nat) := p=«shmuel-(amora)» ∧ 0<own

def direction (p : Person) (own : Nat) := p=«rav-yehudah-b-yechezkel» ∧ 0<own

theorem purchaseGap (own : Nat) (other : Nat) : direction «rav-yehudah-b-yechezkel» own ∧ ¬majority rav own other ↔ 0<own ∧ own≤other := by
  unfold majority direction at *
  grind

theorem closingTheGap (own : Nat) (other : Nat) (gain : Nat) : minority «shmuel-(amora)» own → ¬majority rav own other → (majority rav (own+gain) other ↔ other-own+1≤gain) := by
  unfold majority minority at *
  grind

end Talmud.RobberInventory
