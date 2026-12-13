import VerifiedTalmud.Catalog

namespace Talmud.OldDeed
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:4:1–3.
MODELING: Distinguish the written and delivered textual variants. Apply the reported nonseparation principle after remarriage to the cases classified as old under each variant. -/

def protectedCase (r p : Person) (anchor privateTime : Nat) (remarried : Prop) := r=«rav-yehudah-b-yechezkel» ∧ p=«shmuel-(amora)» ∧ anchor<privateTime ∧ remarried

theorem gap (w d s : Nat) (m : Prop) : protectedCase «rav-yehudah-b-yechezkel» «shmuel-(amora)» w s m ∧ ¬protectedCase «rav-yehudah-b-yechezkel» «shmuel-(amora)» d s m ↔ m ∧ w<s ∧ s≤d := by
  unfold protectedCase at *
  grind

theorem nested (w d s : Nat) (m : Prop) (h : w≤d) (k : protectedCase «rav-yehudah-b-yechezkel» «shmuel-(amora)» d s m) : protectedCase «rav-yehudah-b-yechezkel» «shmuel-(amora)» w s m := by
  unfold protectedCase at *
  grind

end Talmud.OldDeed
