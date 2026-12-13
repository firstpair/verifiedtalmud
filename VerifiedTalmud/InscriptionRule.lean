import VerifiedTalmud.Catalog

namespace Talmud.InscriptionRule
open Catalog

/- SOURCE: Jerusalem Makkot 3:6:1. MODELING: Logical prerequisites
only. Compare the anonymous conjunction with the additional condition
attributed to Shimon ben Judah. No sufficiency for liability assumed. -/

def base (writing mark : Prop) := writing ∧ mark
def stricter (p : Person) (writing mark name : Prop) :=
  p = «rabbi-shimon-b-yehudah» ∧ base writing mark ∧ name

theorem separation (w m n : Prop) :
    (base w m ∧ ¬ stricter «rabbi-shimon-b-yehudah» w m n) ↔ w ∧ m ∧ ¬ n := by
  unfold stricter base
  grind

theorem informative (w m : Prop) :
    (∀ n, stricter «rabbi-shimon-b-yehudah» w m n ↔ n) ↔ base w m := by
  constructor
  · exact fun h => ((h True).mpr trivial).2.1
  · intro h n
    simp [stricter,h]

theorem noCoarseDecision :
    ¬ ∃ rule : Prop → Prop, ∀ w m n : Prop, (n → w) →
      (rule (base w m) ↔ stricter «rabbi-shimon-b-yehudah» w m n) := by
  rintro ⟨_,h⟩
  have k := (h True True True id).mpr ⟨rfl,⟨trivial,trivial⟩,trivial⟩
  exact ((h True True False False.elim).mp k).2.2

theorem agreement (w m n : Prop) :
    (base w m ↔ stricter «rabbi-shimon-b-yehudah» w m n) ↔ (base w m → n) := by
  unfold stricter
  grind

end Talmud.InscriptionRule
