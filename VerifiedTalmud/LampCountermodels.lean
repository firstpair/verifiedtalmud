import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 29b:3-4. The Gemara asks why Rabbi Yehuda’s permission needs all three unattached oil supplies.
MODEL: Test three possible restrictions on his permission, each removing one configuration. Exclude the fused lamp.
-/
namespace Talmud.LampCountermodels
open Catalog

def test (v : Person) (egg clay bowl : Prop) := v=«rabbi-yehudah-b-ilai» ∧ egg ∧ clay ∧ bowl

theorem firstTwo :
    ¬(∀ e c b : Prop, e → c → test «rabbi-yehudah-b-ilai» e c b) := by
  intro h; exact (h True True False trivial trivial).2.2.2

theorem dripCases :
    ¬(∀ e c : Prop, e ∨ c → test «rabbi-yehudah-b-ilai» e c True) ∧ ¬test «rabbi-yehudah-b-ilai» False True True := by
  constructor
  · intro h; exact (h True False (Or.inl trivial)).2.2.1
  · simp [test]

end Talmud.LampCountermodels
