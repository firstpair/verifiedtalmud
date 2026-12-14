import VerifiedTalmud.Catalog

namespace Talmud.FestivalCover
open Catalog

/- SOURCE: Pesachim 6a:11.
MODELING: Distinguish a universal reading of Rav’s direction from the exception in Rava’s qualification. Test compliance rather than inferring a prohibition on voluntary covering. -/

def broad (p : Person) (found : Prop) (covered : Prop) := p=rav ∧ (found → covered)

def narrow (p : Person) (found : Prop) (sacred : Prop) (covered : Prop) := p=rava ∧ (found → ¬sacred → covered)

theorem exceptionInPractice (found : Prop) (sacred : Prop) (covered : Prop) : narrow rava found sacred covered ∧ ¬broad rav found covered ↔ found ∧ sacred ∧ ¬covered := by
  unfold broad narrow at *
  grind

theorem voluntaryCompliance (found : Prop) (sacred : Prop) : found → sacred → ∀ b : Prop, narrow rava found sacred b ∧ (broad rav found b ↔ b) := by
  unfold broad narrow at *
  grind

end Talmud.FestivalCover
