import VerifiedTalmud.Catalog

namespace Talmud.CutCondition
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:8:1.
MODELING: For the goods attached to the ground compare an actual cutting time with a prior sale conditional on cutting. Treat completion at or before sale as already cut. Model initial permission, without deciding enforcement or later breach. -/

def permitted (p : Option Person) (cut sale : Nat) (condition : Prop) :=
  cut≤sale ∨ (p=some «rabbi-yehudah-b-ilai» ∧ condition)

theorem gap (c s : Nat) (a : Prop) :
    (permitted (some «rabbi-yehudah-b-ilai») c s a ∧ ¬permitted none c s a) ↔
    s<c ∧ a := by
  unfold permitted
  grind

theorem delay (c s k : Nat) (a : Prop) :
    (¬permitted (some «rabbi-yehudah-b-ilai») c s a ∧
      permitted (some «rabbi-yehudah-b-ilai») c (s+k) a) ↔ ¬a ∧ s<c ∧ c-s≤k := by
  simp [permitted]
  grind

end Talmud.CutCondition
