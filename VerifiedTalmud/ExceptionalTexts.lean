import VerifiedTalmud.Catalog
/-! Keritot 6a:6–14. SOURCE: the response narrows the report
about fragrance to after the smoke rises. Track the proposed counterexamples
and the two grounds for blocking generalization separately. MODEL:
test only the two pairs explicitly considered. -/
namespace Talmud.ExceptionalTexts
open Catalog

def exempt (via sage origin : Person) (rising now : Nat) :=
  via = «rabbi-shimon-b-pazzi» ∧ sage = «rabbi-yehoshua-b-levi» ∧ origin = «bar-kappara» ∧ rising ≤ now

theorem boundary (r t : Nat) :
    (¬ exempt «rabbi-shimon-b-pazzi» «rabbi-yehoshua-b-levi» «bar-kappara» r t ∧ exempt «rabbi-shimon-b-pazzi» «rabbi-yehoshua-b-levi» «bar-kappara» r (t+1)) ↔ r=t+1 := by
  simp [exempt]; omega

theorem recover (r s : Nat) :
    (∀ t, exempt «rabbi-shimon-b-pazzi» «rabbi-yehoshua-b-levi» «bar-kappara» r t ↔ exempt «rabbi-shimon-b-pazzi» «rabbi-yehoshua-b-levi» «bar-kappara» s t) ↔ r=s := by
  simp [exempt]
  constructor
  · intro h; have a := h r; have b := h s; omega
  · rintro rfl t; rfl

inductive Item | ashes | garments | heifer deriving DecidableEq
open Item
def retained (view : Option Person) (i : Item) :=
  i ≠ garments ∨ view ≠ some «rabbi-dosa»
def pair (view : Option Person) (i : Item) :=
  retained view ashes ∧ retained view i ∧ i ≠ ashes

theorem original (v : Option Person) :
    pair v garments ↔ v ≠ some «rabbi-dosa» := by simp [pair,retained]

theorem replacement (i : Item) :
    pair (some «rabbi-dosa») i ↔ i = heifer := by cases i <;> simp [pair,retained]

theorem both (i : Item) :
    (pair none i ∧ pair (some «rabbi-dosa») i) ↔ i = heifer := by
  rw [replacement]; cases i <;> simp [pair,retained]

def blocked (view : Option Person) (generalize limits : Prop) :=
  ∃ i, pair view i ∧ (¬ generalize ∨ (i = heifer ∧ limits))

theorem why (g l : Prop) :
    blocked (some «rabbi-dosa») g l ↔ ¬ g ∨ l := by simp [blocked,replacement]

theorem robust (v : Option Person) : ∀ g, blocked v g True :=
  fun _ => ⟨heifer,by simp [pair,retained],Or.inr ⟨rfl,trivial⟩⟩

theorem essential (l : Prop) : (∀ g, blocked (some «rabbi-dosa») g l) ↔ l := by
  simp only [why]
  exact ⟨fun h => (h True).resolve_left (by simp), fun h _ => Or.inr h⟩

end Talmud.ExceptionalTexts
