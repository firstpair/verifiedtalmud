import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63a:22. Ami bar Mattana transmits Shmuel's extension of the warning to even one commandment.
MODEL: A trigger for the warning, not a prediction of outcomes. Other lapses are counted separately from neglected study.
-/
namespace Talmud.LaxityScope
open Catalog

def warned (v : Person) (study : Prop) (other : Nat) :=
  study ∨ ((v=«rav-ami-b-mattana» ∨ v=«shmuel-(amora)») ∧ other>0)

theorem difference (s : Prop) (n : Nat) :
    warned «rav-ami-b-mattana» s n ∧ ¬warned «rabbi-yoshiah» s n ↔ ¬s ∧ n>0 := by
  simp [warned,«rav-ami-b-mattana»,«shmuel-(amora)»,«rabbi-yoshiah»]; grind

theorem transition (s : Prop) (n : Nat) :
    ¬warned «rav-ami-b-mattana» s n ∧ warned «shmuel-(amora)» s (n+1) ↔ ¬s ∧ n=0 := by
  simp [warned] <;> grind

end Talmud.LaxityScope
