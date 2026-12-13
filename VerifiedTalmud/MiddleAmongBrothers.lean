import VerifiedTalmud.Catalog

namespace Talmud.MiddleAmongBrothers
open Catalog

/- SOURCE: Sotah 42b:5.
MODELING: Test Shmuel's middle reading of the epithet as an exact middle in an ordered sibling group including the subject. Do not assume an actual group size or a particular ordering criterion. -/

def middle (p : Person) (earlier : Nat) (later : Nat) (total : Nat) := p=«shmuel-(amora)» ∧ earlier=later ∧ total=earlier+1+later

theorem oddTotal (earlier : Nat) (later : Nat) (total : Nat) : middle «shmuel-(amora)» earlier later total → total=2*earlier+1 ∧ total=2*later+1 := by
  unfold middle at *
  grind

theorem additionalMembers (earlier : Nat) (later total a b : Nat) : middle «shmuel-(amora)» earlier later total → (middle «shmuel-(amora)» (earlier+a) (later+b) (total+a+b) ↔ a=b) := by
  unfold middle at *
  grind

end Talmud.MiddleAmongBrothers
