import VerifiedTalmud.Catalog

namespace Talmud.FastAccounts
open Catalog

/- SOURCE: Berakhot 31b:24–25.
MODELING: Elazar reports Yose ben Zimra on two different consequences. Consider the initial accounting before any subsequent fast. -/

def effect (p : Person) (fast : Prop) (released : Prop) (delightDebt : Prop) := p=«rabbi-yosei-b-zimra» ∧ (fast → released ∧ delightDebt)

theorem separateAccounts (fast : Prop) (released : Prop) (delightDebt : Prop) : effect «rabbi-yosei-b-zimra» fast released delightDebt → fast → ¬(released → ¬delightDebt) := by
  unfold effect at *
  grind

theorem counterevidence (fast : Prop) (released : Prop) (delightDebt : Prop) : effect «rabbi-yosei-b-zimra» fast released delightDebt → (¬released ∨ ¬delightDebt) → ¬fast := by
  unfold effect at *
  grind

end Talmud.FastAccounts
