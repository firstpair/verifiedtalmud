import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WheatAndFlax
open Catalog
set_option autoImplicit false

def household (p : Person) (w f a b : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a → w) ∧ (b → f))

def attribution4 : List String := ["אשכחיה", "רבי", "יוסי", "לאליהו", "א\"ל", "כתיב", "אעשה", "לו", "עזר", "במה", "אשה", "עוזרתו", "לאדם", "א\"ל", "אדם", "מביא", "חיטין", "חיטין", "כוסס", "פשתן", "פשתן", "לובש", "לא", "נמצאת", "מאירה", "עיניו", "ומעמידתו", "על", "רגליו"]

def participant (p : Person) : Bool :=
  if p = «elijah» then decide ((attribution4.drop 3).take 1 = ["לאליהו"]) else
  false

theorem both (w f a b : Prop) (x : household «rabbi-yose-b-chalafta» w f a b) : (participant «elijah» = true) ∧
    ((a ∧ b → w ∧ f) ∧ (¬w → ¬(a ∧ b))) := by
  refine ⟨by decide, ?_⟩
  unfold household at *
  grind

theorem partialUse : (participant «elijah» = true) ∧
    (household «rabbi-yose-b-chalafta» True False True False ∧ household «rabbi-yose-b-chalafta» False True False True ∧ ¬household «rabbi-yose-b-chalafta» False False True True) := by
  refine ⟨by decide, ?_⟩
  unfold household at *
  grind

end Talmud.WheatAndFlax
