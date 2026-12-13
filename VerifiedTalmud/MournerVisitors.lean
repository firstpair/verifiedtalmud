import VerifiedTalmud.Catalog

namespace Talmud.MournerVisitors
open Catalog

/- SOURCE: Moed Katan 21a:10–16.
MODELING: Count separate arrivals of new visitors on the second day after initial donning. Ulla and Judah ben Tema require removal followed by replacement even repeatedly. Rava’s statement here is a competing position. The question posed against him is left open. -/

def changes (p : Person) (arrivals : Nat) :=
  if p=«ulla» ∨ p=«yehudah-b-tema» then 2*arrivals else 0

theorem gap (n : Nat) : (changes «ulla» n ≠ changes rava n) ↔ 0<n := by
  have x : rava ≠ «ulla» := by decide
  have y : rava ≠ «yehudah-b-tema» := by decide
  simp [changes,x,y] <;> omega

theorem recover (n a b : Nat) : changes «yehudah-b-tema» n = changes «ulla» a + changes «ulla» b ↔ n=a+b := by
  simp [changes] <;> omega

end Talmud.MournerVisitors
