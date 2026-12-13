import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 65a:7. Rava enumerates stages in 65a:6–8 and adds the age condition for inherited land.
MODEL: Ordinal stages, assumed cumulative. Treat the twenty-year condition as an additional gate, not an independent authorization.
-/
namespace Talmud.CapacityLadder
open Catalog

def transact (v : Person) (stage age : Nat) (inheritedLand : Prop) :=
  v = «rava» ∧ 2 ≤ stage ∧ (inheritedLand → 20 ≤ age)

theorem distinction (s a : Nat) :
    transact «rava» s a False ∧ ¬ transact «rava» s a True ↔ 2 ≤ s ∧ a < 20 := by
  simp [transact]
  omega

theorem birthday (s a : Nat) :
    (¬ transact «rava» s a True ∧ transact «rava» s (a+1) True) ↔ s ≥ 2 ∧ a = 19 := by
  simp [transact]
  omega

theorem laterStage (s a : Nat) (h : s ≥ 3) :
    transact «rava» s a True ↔ transact «rava» 2 a True := by
  simp [transact]
  omega

end Talmud.CapacityLadder
