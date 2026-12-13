import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 21b:14-16. Rabbi Yehuda reports Ben Bukhri’s testimony and Rabban Yohanan ben Zakkai’s contrary requirement.
MODEL: Compare blameless outcomes on this contribution issue. Under the voluntary reading a donation must pass to the community. Flag r selects the mandatory reading, where an ordinary obligatory payment is assumed to qualify automatically.
-/
namespace Talmud.PriestlyShekelTransfer
open Catalog

def test (v w : Person) (r p c : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabban-yochanan-b-zakkai» ∧ ((r → p) ∧ (¬r → p → c))

theorem criterion (p c : Prop) :
    test «rabbi-yehudah-b-ilai» «rabban-yochanan-b-zakkai» True p c ∧ test «rabbi-yehudah-b-ilai» «rabban-yochanan-b-zakkai» False p c ↔ p ∧ c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabban-yochanan-b-zakkai»] at * <;> grind

theorem boundary (p c : Prop) :
    (test «rabbi-yehudah-b-ilai» «rabban-yochanan-b-zakkai» True p c ↔ ¬test «rabbi-yehudah-b-ilai» «rabban-yochanan-b-zakkai» False p c) ↔ ¬p ∨ ¬c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabban-yochanan-b-zakkai»] at * <;> grind

end Talmud.PriestlyShekelTransfer
