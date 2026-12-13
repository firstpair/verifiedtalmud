import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 77b:5. Rabbi Yehuda treats two hundred zuz as incompatible with a yoke alone. The Rabbis reject price as proof.
MODEL: Model only this exclusion argument via an upper bound on plausible yoke-only prices. Assume no third possible sale.
-/
namespace Talmud.YokeSignal
open Catalog

def test (v : Person) (price limit : Nat) := v=«rabbi-yehudah-b-ilai» ∧ limit<price

theorem uncertain (lo hi p : Nat) :
    (test «rabbi-yehudah-b-ilai» p lo ∧ ¬test «rabbi-yehudah-b-ilai» p hi) ↔ lo<p ∧ p≤hi := by
  simp [test] at * <;> omega

theorem stable (u : Nat) :
    (∀ n, n≤u → test «rabbi-yehudah-b-ilai» 200 n) ↔ u≤199 := by
  constructor
  · intro h; have a:=h u (by omega); unfold test at a; omega
  · intro h n a; exact ⟨rfl,by omega⟩

end Talmud.YokeSignal
