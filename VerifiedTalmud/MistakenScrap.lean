import VerifiedTalmud.Catalog

namespace Talmud.MistakenScrap
open Catalog

/- SOURCE: Avodah Zarah 71b:9–10.
MODELING: Fix the mistaken scrap transaction and discovery after taking possession. Model Rava’s distinction between genuine error and the appearance created by payment. -/

def report (p : Person) (paid error appearance : Prop) := p=rava ∧ error ∧ (paid ↔ appearance)

theorem pair (e f a b : Prop) (h : report rava True e a) (k : report rava False f b) : e ∧ f ∧ a ∧ ¬b := by
  unfold report at *
  grind

theorem impossible : ¬∃ g : Prop → Prop, ∀ paid, report rava paid True (g True) := by
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold report at a b; grind

end Talmud.MistakenScrap
