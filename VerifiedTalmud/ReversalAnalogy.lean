import VerifiedTalmud.Catalog

namespace Talmud.ReversalAnalogy
open Catalog

/- SOURCE: Bava Batra 31b:5–9.
MODELING: Distinguish reversal in a land dispute from the objection based on later witness testimony. The analogy requires an added bridge. Keep intention to act and subsequent action at different stages. -/

def land (p : Person) (reverse : Prop) := p = «rav-nachman-b-yaakov» ∧ reverse
def later (reader : Person) (reopen : Prop) := reader = «rabbi-menahem-b-r-yose» ∧ ¬ reopen

theorem bridge {r m : Prop} (n : land «rav-nachman-b-yaakov» r)
    (y : later «rabbi-menahem-b-r-yose» m) :
    ¬ (r → m) ∧ ¬ (¬ m → ¬ r) := by
  exact ⟨fun e => y.2 (e n.2),fun e => e y.2 n.2⟩

theorem notForced (r : Prop) :
    ∃ m, later «rabbi-menahem-b-r-yose» m ∧
      (land «rav-nachman-b-yaakov» r ↔ r) := by
  exact ⟨False,⟨rfl,id⟩,by simp [land]⟩

def stages (judge : Person) (proposal hold action : Nat) :=
  judge = «rav-nachman-b-yaakov» ∧ proposal < hold ∧ hold < action

theorem mistakenIdentification {p h a : Nat}
    (s : stages «rav-nachman-b-yaakov» p h a) :
    2 ≤ a-p ∧ ∃ intent : Nat → Prop, intent p ∧ ¬ intent h ∧ intent a := by
  unfold stages at s
  exact ⟨by omega, fun i => i ≠ h, by omega, fun e => e rfl, by omega⟩

end Talmud.ReversalAnalogy
