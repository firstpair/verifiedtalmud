import VerifiedTalmud.Catalog

namespace Talmud.PairedWitnesses
open Catalog
set_option autoImplicit false

/-! Two reports about Eliezer reverse the evidentiary stages.
Counts refer to qualifying witnesses at each distinct stage. -/
inductive View where | mishnah | transmitted | joshua
def authority : View → Person
  | .joshua => «rabbi-yehoshua-b-hananyah»
  | _ => «rabbi-eliezer-b-hyrcanus»
def via : View → Option Person
  | .transmitted => some «rabbi-yose-b-yehudah»
  | _ => none

def enough (v : View) (a b : Nat) (ownA ownB : Prop) :=
  match v with
  | .mishnah => 2 ≤ a ∧ (1 ≤ b ∨ ownB)
  | .transmitted => (1 ≤ a ∨ ownA) ∧ 2 ≤ b
  | .joshua => 2 ≤ a ∧ 2 ≤ b

theorem robust (x y : Nat) (s t : Prop) :
    (∀ v, authority v = «rabbi-eliezer-b-hyrcanus» → enough v x y s t) ↔
    enough .joshua x y s t := by
  constructor
  · intro h
    exact ⟨(h .mishnah rfl).1,(h .transmitted rfl).2⟩
  · rintro ⟨a,b⟩ v _
    cases v <;> simp [enough] <;> omega

theorem testimony_first (v : View) (n : Nat) (k : 2 ≤ n) :
    enough v 0 n True False ↔ via v = some «rabbi-yose-b-yehudah» := by
  cases v <;> simp [enough,via,k]

theorem neither_alone (v : View) : ¬enough v 0 0 True True := by
  cases v <;> simp [enough]

theorem total_insufficient (n : Nat) (k : 2 ≤ n) :
    ∃ x y u w, x+y = n ∧ u+w = n ∧
      enough .mishnah x y True True ∧ ¬enough .mishnah u w True True := by
  exact ⟨n,0,0,n,by omega,by omega,⟨k,Or.inr trivial⟩,fun h => (by omega : ¬2 ≤ (0:Nat)) h.1⟩

end Talmud.PairedWitnesses
