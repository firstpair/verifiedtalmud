import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:4:4. Resh Lakish distinguishes the initial condition. Yohanan denies the ketubah even when both stages were silent. The Caesarean explanation introduces consummation.
MODEL: Hold final silence and the adverse finding fixed. Compare conditional claims to a specified amount.
-/
namespace Talmud.SilentMarriage
open Catalog

def due (v : Person) (conditioned completed : Bool) (n : Nat) :=
  if v=«rabbi-shimon-b-lakish» ∧ !conditioned ∧ completed then n else 0

theorem dispute (c k : Bool) (n : Nat) :
    due «rabbi-shimon-b-lakish» c k n ≠ due «rabbi-yochanan-b-napacha» c k n ↔
    c=false ∧ k=true ∧ 0<n := by
  cases c <;> cases k <;> simp [due,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> omega

theorem variation (n : Nat) (h : 0<n) (c : Bool) :
    (∀ k, due «rabbi-shimon-b-lakish» c k n = due «rabbi-yochanan-b-napacha» c k n) ↔
    c=true := by
  cases c <;> simp [due,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> omega

end Talmud.SilentMarriage
