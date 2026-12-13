import VerifiedTalmud.Catalog

namespace Talmud.TarfonDelay
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:11:10.
MODELING: Distinguish the exceptions allowing immediate marriage for a widower from Tarfon’s reported delay of thirty days in a different respect. Keep the two clocks separate. -/

def opening (festivals : Nat) (children : Prop) (help : Prop) (small : Prop) := ¬children ∨ ¬help ∨ small ∨ 3≤festivals

def account (p : Person) (days : Nat) (small : Prop) := p=«rabbi-tarfon» ∧ small ∧ 30≤days

theorem independentClocks (days : Nat) (festivals : Nat) (children : Prop) (help : Prop) (small : Prop) : account «rabbi-tarfon» days small → festivals<3 → opening festivals children help small ∧ 30≤days := by
  unfold opening account at *
  grind

theorem ordinaryCase (festivals : Nat) (children : Prop) (help : Prop) (small : Prop) : children → help → festivals<3 → (opening festivals children help small ↔ small) := by
  unfold opening at *
  grind

end Talmud.TarfonDelay
