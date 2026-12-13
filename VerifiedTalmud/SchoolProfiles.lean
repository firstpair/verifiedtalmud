import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 4:3:1. The schools agree in the final case. The first two categories differ in classification.
MODEL: Profile for one tested state of moisture. Leave the effect of the saliva comparison as a parameter, without importing a rule from elsewhere.
-/
namespace Talmud.SchoolProfiles


inductive School where | shammai | hillel
open School

def profile (s : School) (likeSaliva : Prop) : Prop × Prop × Prop :=
  match s with
  | shammai => (False,likeSaliva,True)
  | hillel => (likeSaliva,True,True)

theorem noAgreement (p : Prop) : profile shammai p ≠ profile hillel p := by
  simp [profile] <;> grind

theorem complement (p : Prop) :
    ((profile shammai p).1 ↔ (profile hillel p).1) ↔
    ¬ ((profile shammai p).2.1 ↔ (profile hillel p).2.1) := by
  simp [profile]

theorem indistinct (s : School) (p : Prop) :
    (profile s p).2.2 ∧ (¬(profile s p).1 ∨ (profile s p).2.1) := by
  cases s <;> simp [profile]

end Talmud.SchoolProfiles
