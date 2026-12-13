import VerifiedTalmud.Catalog

namespace Talmud.JerichoReprimands
open Catalog

/- SOURCE: Pesachim 56a:11.
MODELING: Yehuda’s report counts three reprimanded and three unreprimanded practices. Both groups lack approval. Count only these practices. -/

def report (p : Person) (opposed : Nat) (silent : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ opposed=3 ∧ silent=3 ∧ total=opposed+silent

theorem totalDisapproval (opposed : Nat) (silent : Nat) (total : Nat) : report «rabbi-yehudah-b-ilai» opposed silent total → 2*opposed=total ∧ total=6 := by
  unfold report at *
  grind

theorem silenceIsInsufficient (opposed : Nat) (silent : Nat) (total : Nat) : report «rabbi-yehudah-b-ilai» opposed silent total → total-opposed=3 ∧ opposed<total := by
  unfold report at *
  grind

end Talmud.JerichoReprimands
