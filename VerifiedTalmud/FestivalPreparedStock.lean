import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 31b:2. The baraita excludes the stack of beams and a beam broken on the Festival for lack of preparation.
MODEL: Model two independent barriers to prepared status, assuming stock still reserved for construction or an unanticipated change during the day. Passing this screen alone guarantees no permission.
-/
namespace Talmud.FestivalPreparedStock
open Catalog

def test (r : Prop) (b f : Nat) := ¬r ∧ b<f

theorem criterion (b f : Nat) (r : Prop) :
    test False b f ∧ ¬test r b f ↔ r ∧ b<f := by
  simp [test] at * <;> grind

theorem boundary (b f k : Nat) (r : Prop) (q : test r b f) :
    ¬test r (b+k) f ↔ f-b≤k := by
  simp [test] at * <;> grind

end Talmud.FestivalPreparedStock
