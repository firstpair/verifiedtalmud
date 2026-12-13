import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 4:4:2. Two objections to treating Tarfon’s entry as decisive in the dispute of §1.
MODEL: Test alternative grounds for entry, without asserting that either occurred.
-/
namespace Talmud.TarfonAlternatives
open Catalog

def explains (actor view : Person) (distance : Nat) (prior : Prop) :=
  actor = «rabbi-tarfon» ∧
    (view = «rabbi-yehudah-b-ilai» ∨ distance ≤ 2000 ∨ prior)

theorem exclusive (n : Nat) (p : Prop) :
    (explains «rabbi-tarfon» «rabbi-yehudah-b-ilai» n p ∧
      ¬ explains «rabbi-tarfon» «rabbi-meir» n p) ↔ 2000<n ∧ ¬p := by
  simp [explains, «rabbi-yehudah-b-ilai», «rabbi-meir»]

theorem sameReport :
    explains «rabbi-tarfon» «rabbi-meir» 2000 False ∧
    explains «rabbi-tarfon» «rabbi-meir» 2001 True ∧
    ¬ explains «rabbi-tarfon» «rabbi-meir» 2001 False := by
  simp [explains, «rabbi-meir», «rabbi-yehudah-b-ilai»]

end Talmud.TarfonAlternatives
