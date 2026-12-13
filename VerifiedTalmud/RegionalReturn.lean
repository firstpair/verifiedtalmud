import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:2:3. A comparison about wildlife is followed by Diocletian's reported relocation of deer. The argument about people predicts either staying or returning.
MODEL: distinguish the report about deer from the prediction about people. An animal returning after thirteen years need not have remained throughout.
-/
namespace Talmud.RegionalReturn
open Catalog

def episode (ruler : Person) (home : Nat → Prop) :=
  ruler = «diocletian» ∧ ¬home 0 ∧ home 13

def eventuallyHome (home : Nat → Prop) := ∃ n, 0<n ∧ home n

theorem evidence (d : Nat → Prop) (h : episode «diocletian» d) :
    eventuallyHome d ∧ ¬(∀ n, d n) := by
  exact ⟨⟨13,by decide,h.2.2⟩,fun all => h.2.1 (all 0)⟩

theorem noAutomaticTransfer (residents : Nat → Prop) :
    (∀ deer, episode «diocletian» deer → eventuallyHome residents) ↔
      eventuallyHome residents := by
  constructor
  · intro h
    exact h (fun n => n=13) ⟨rfl,by decide,rfl⟩
  · exact fun h _ _ => h

theorem unobserved (t : Nat) (p : 0<t) (q : t ≠ 13) :
    ∃ d e, episode «diocletian» d ∧ episode «diocletian» e ∧ d t ∧ ¬e t := by
  exact ⟨fun n => n=t ∨ n=13,fun n => n=13,by simp [episode]; omega⟩

end Talmud.RegionalReturn
