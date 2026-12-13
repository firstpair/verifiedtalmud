import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 13a:10-12. The discussion corrects the initial reading of Yose’s two remaining stalks by distinguishing the initial three.
MODEL: Model only Yose’s stated initial and remaining minima. Do not apply the contested account of the Sages or the separate rule about cut ends.
-/
namespace Talmud.HyssopStart
open Catalog

def acceptable (v : Person) (start lost : Nat) :=
  v=«rabbi-yose-b-chalafta» ∧ 3≤start ∧ 2≤start-lost

theorem minimum (n d : Nat) :
    acceptable «rabbi-yose-b-chalafta» n d ↔ max 3 (d+2)≤n := by
  simp [acceptable]; omega

theorem counter (n d : Nat) :
    2≤n-d ∧ ¬acceptable «rabbi-yose-b-chalafta» n d ↔ n=2 ∧ d=0 := by
  simp [acceptable]; omega

end Talmud.HyssopStart
