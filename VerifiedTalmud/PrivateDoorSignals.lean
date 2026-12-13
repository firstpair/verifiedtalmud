import VerifiedTalmud.Catalog

namespace Talmud.PrivateDoorSignals
open Catalog

/- SOURCE: Berakhot 62b:4–5.
MODELING: Use locked and open as exhaustive signals for the chamber. Test whether an invitation can be accounted for by vacancy or by the exceptional concern attributed to Rav Safra. Do not infer health advice. -/

def signal (locked : Prop) (vacant : Prop) := vacant ↔ ¬locked

def account (p : Person) (vacant : Prop) (urgent : Prop) (invite : Prop) := p=«rav-safra» ∧ (invite → vacant ∨ urgent)

theorem occupiedInvitation (locked : Prop) (vacant : Prop) (urgent : Prop) (invite : Prop) : signal locked vacant → account «rav-safra» vacant urgent invite → locked → invite → urgent ∧ ¬vacant := by
  unfold signal account at *
  grind

theorem ordinaryCase (locked : Prop) (vacant : Prop) (urgent : Prop) (invite : Prop) : signal locked vacant → ¬urgent → (account «rav-safra» vacant urgent invite ↔ (invite → ¬locked)) := by
  unfold signal account at *
  grind

end Talmud.PrivateDoorSignals
