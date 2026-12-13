import VerifiedTalmud.Catalog

namespace Talmud.VocalAct
open Catalog

/- SOURCE: Bava Metzia 90b:13.
MODELING: Contrast the two views of voice as action. Count an independent physical act as sufficient on either view, holding other conditions fixed. -/

def vocalAct (p : Person) (voice : Prop) (physical : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (voice ∨ physical)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (physical))

theorem contrast (voice : Prop) (physical : Prop) : vocalAct «rabbi-yochanan-b-napacha» voice physical ∧ ¬vocalAct «rabbi-shimon-b-lakish» voice physical ↔ voice ∧ ¬physical := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold vocalAct; grind

theorem intersection (voice : Prop) (physical : Prop) : vocalAct «rabbi-yochanan-b-napacha» voice physical ∧ vocalAct «rabbi-shimon-b-lakish» voice physical ↔ physical := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold vocalAct; grind

end Talmud.VocalAct
