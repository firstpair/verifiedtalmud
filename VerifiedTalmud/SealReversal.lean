import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:2:2. Hezekiah and Azariahu as king and high priest. The seal protocol in §3 reverses the chain.
MODEL: Five office positions indexed from zero. Apply the procedure to the preceding officeholders as an illustration only.
-/
namespace Talmud.SealReversal
open Catalog

def place (p : Person) (opening : Bool) :=
  let k : Nat := if p=«hezekiah» then 4 else if p=«azariahu-the-governor-of-gods-house» then 3 else 0
  if opening then 4-k else k

theorem invariant (b : Bool) :
    place «hezekiah» b + place «hezekiah» (!b) =
    place «azariahu-the-governor-of-gods-house» b + place «azariahu-the-governor-of-gods-house» (!b) := by
  cases b <;> decide

theorem adjacency (b : Bool) :
    (place «hezekiah» b + 1 = place «azariahu-the-governor-of-gods-house» b) ↔ b=true := by
  cases b <;> decide

theorem midpoint (k : Nat) (h : k≤4) : 4-k=k ↔ k=2 := by omega

end Talmud.SealReversal
