import VerifiedTalmud.Catalog
/-! 95b:13–14. STRUCTURE The three named pairs in the rule for monetary assessment of improvement. -/
namespace Talmud.ThreeImprovements
open Catalog

inductive Role where | firstborn | ordinary | creditor | buyer | heirs deriving DecidableEq
def pair (via source : Person) (a b : Role) :=
  via = «rav-nachman-b-yaakov» ∧ source = «shmuel-(amora)» ∧
    ((a = .firstborn ∧ b = .ordinary) ∨ (a = .creditor ∧ (b = .buyer ∨ b = .heirs)))

theorem oneSide (x y z : Role) (h : pair «rav-nachman-b-yaakov» «shmuel-(amora)» x z) (k : pair «rav-nachman-b-yaakov» «shmuel-(amora)» y z) : x = y := by
  unfold pair at *; grind

theorem twoOthers (a : Role) :
    (∃ b c, b ≠ c ∧ pair «rav-nachman-b-yaakov» «shmuel-(amora)» a b ∧ pair «rav-nachman-b-yaakov» «shmuel-(amora)» a c) ↔ a = .creditor := by
  constructor
  · rintro ⟨b,c,e,h,k⟩; unfold pair at *; grind
  · rintro rfl; exact ⟨.buyer,.heirs,by decide,by unfold pair; decide,by unfold pair; decide⟩

end Talmud.ThreeImprovements
