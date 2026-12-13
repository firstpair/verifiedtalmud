import VerifiedTalmud.Catalog

namespace Talmud.HoneyWineVessels
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 20:2:1.
MODELING: Compare Judah’s fixed vessel with Zadok’s guest-dependent suggestion. Assume a limit equal to vessel capacity under Judah and one unit per guest under the alternative. Leave the identity of Zadok open. -/

def amount (p : Option Person) (capacity guests n : Nat) :=
  n≤(if p=some «rabbi-yehudah-b-ilai» then capacity else guests)

theorem agree (c g : Nat) : (∀ n, amount (some «rabbi-yehudah-b-ilai») c g n ↔ amount none c g n) ↔ c=g := by
  simp [amount]
  constructor
  · intro h; have x := h c; have y := h g; omega
  · intro h n; omega

theorem overflow (c g : Nat) : (amount none c g g ∧ ¬amount (some «rabbi-yehudah-b-ilai») c g g) ↔ c<g := by
  simp [amount] <;> omega

end Talmud.HoneyWineVessels
