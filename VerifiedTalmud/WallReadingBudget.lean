import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 6b:8-12. Rabbi Shimon’s vocalized count gives six mentions with two reserved. The Rabbis can derive their count from spelling or from an extra reservation for roofing.
MODEL: The last wall counts as one handbreadth, all full walls have common width. Compare two proposed explanations only.
-/
namespace Talmud.WallReadingBudget
open Catalog

def length (mentions reserved width : Nat) := (mentions-reserved-1)*width+1
def walls (v : Person) (width : Nat) := if v=«shimon-bar-yochai» then length 6 2 width else length 4 1 width

theorem coincidence (w : Nat) (h : 0<w) :
    length 4 1 w=length 6 3 w ∧ walls «shimon-bar-yochai» w=length 4 1 w+w ∧ length 4 1 w<walls «shimon-bar-yochai» w := by
  simp [walls,length]; omega

theorem recover (w r : Nat) (h : 0<w) :
    length 6 r w+w=walls «shimon-bar-yochai» w ↔ r=3 := by
  rw [(coincidence w h).2.1, Nat.add_right_cancel_iff]
  simp [length]
  rw [Nat.mul_right_cancel_iff h]; omega

end Talmud.WallReadingBudget
