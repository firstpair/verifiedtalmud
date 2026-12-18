import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ProphetDispute
open Catalog
set_option autoImplicit false

def scopeOf (p : Person) (i t : Prop) := p=«abaye» ∧ i ∨ p=«rava» ∧ (i ∨ t)

def attribution7 : List String := ["אביי", "סבר", "לה", "כרב", "חסדא", "ומתרץ", "לה", "כרב", "חסדא", "רבא", "סבר", "לה", "כרב", "המנונא", "ומתרץ", "לה", "כרב", "המנונא"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution7.drop 1).take 4 = ["סבר", "לה", "כרב", "חסדא"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution7.drop 10).take 4 = ["סבר", "לה", "כרב", "המנונא"]) else
  false

theorem difference (i t : Prop) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((scopeOf «rava» i t ∧ ¬scopeOf «abaye» i t) ↔ ¬i ∧ t) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  unfold scopeOf at *
  grind

theorem shared (i t : Prop) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((scopeOf «rava» i t ↔ scopeOf «abaye» i t) ↔ i ∨ ¬t) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «rava» := by decide
  unfold scopeOf at *
  grind

end Talmud.ProphetDispute
