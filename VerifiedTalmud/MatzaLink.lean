import VerifiedTalmud.Catalog

namespace Talmud.MatzaLink
open Catalog

/- SOURCE: Pesachim 28b:1–3.
MODELING: Compare only the biblical prohibition on eating. Consider times before the end of Passover, with noon on the eve preceding the beginning of the matza period. Exclude benefit and the rabbinic safeguards. -/

def ban (p : Person) (noon night now : Nat) :=
  (if p=«rabbi-yehudah-b-ilai» then noon else night) ≤ now

theorem gap (a b n : Nat) : (ban «rabbi-yehudah-b-ilai» a b n ∧ ¬ban «shimon-bar-yochai» a b n) ↔ a≤n ∧ n<b := by
  have x : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [ban,x]

theorem duration (a b k : Nat) : (∃ n, ban «rabbi-yehudah-b-ilai» a b n ∧ ¬ban «shimon-bar-yochai» a b (n+k)) ↔ a+k<b := by
  have x : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [ban,x]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨a,by omega⟩

end Talmud.MatzaLink
