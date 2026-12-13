import VerifiedTalmud.Catalog

namespace Talmud.CraftExample
open Catalog

/- SOURCE: Berakhot 63a:14.
MODELING: Bar Kappara’s conjunctive criterion and Hisda’s illustration. Test the consequences of accepting the craft as an illustration without claiming uniqueness. -/

def eligible (p : Person) (clean : Prop) (easy : Prop) := p=«bar-kappara» ∧ clean ∧ easy

def illustration (p : Person) (clean : Prop) (easy : Prop) (candidate : Prop) := p=«rav-chisda» ∧ (candidate → clean ∧ easy)

theorem conjunctiveBurden (clean : Prop) (easy : Prop) (candidate : Prop) : candidate → (¬illustration «rav-chisda» clean easy candidate ↔ ¬eligible «bar-kappara» clean easy) := by
  unfold eligible illustration at *
  grind

theorem noUniqueness (clean : Prop) (easy : Prop) : eligible «bar-kappara» clean easy → illustration «rav-chisda» clean easy False := by
  unfold eligible illustration at *
  grind

end Talmud.CraftExample
