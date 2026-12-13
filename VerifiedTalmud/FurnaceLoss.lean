import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 29a:5-7. Rav’s account of Solomon’s lamps prompts an objection from Rabbi Yose son of Rabbi Yehuda’s report of eighty refinings.
MODEL: Represent one talent by a positive integral number of the smaller dinar units. Test a hypothetical equal loss per firing across both accounts. No claim about metallurgy.
-/
namespace Talmud.FurnaceLoss
open Catalog

def loss (v : Person) (talent change rounds : Nat) :=
  if v=«rav» then rounds=1000 ∧ change+talent=1000*talent
  else rounds=80 ∧ change=1

theorem rate (t a b r s : Nat) (p : 0<t) (h : loss «rav» t a r) (k : loss «rabbi-yose-b-yehudah» t b s) :
    80*a>1000*b ∧ r=1000 ∧ s=80 := by
  simp [loss,«rav»,«rabbi-yose-b-yehudah»] at *; omega

theorem totalLoss (t a r : Nat) (h : loss «rav» t a r) :
    10*a=9990*t ∧ 10*r=10000 := by
  simp [loss] at *; omega

end Talmud.FurnaceLoss
