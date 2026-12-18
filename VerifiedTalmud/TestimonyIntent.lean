import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TestimonyIntent
open Catalog
set_option autoImplicit false

def denial (p : Person) (w l i : Prop) := p=«abaye» ∧ ((l → w) ∧ (l → i))

def attribution7 : List String := ["אמר", "אביי", "מודה", "רבי", "מאיר", "לחכמים", "שאם", "אמרו", "לו", "שנים", "יודע", "אתה", "בעדות", "פלוני", "והוא", "אומר", "לא", "ידעתי", "פטור", "דאי", "בעי", "אמר", "לא", "נתכוונתי", "לעדות:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution7.drop 3).take 2 = ["רבי", "מאיר"]) else
  false

theorem defense (w l i : Prop) (x : denial «abaye» w l i) (y : w) (z : ¬i) : (participant «rabbi-meir» = true) ∧
    (¬l ∧ ¬(w → l)) := by
  refine ⟨by decide, ?_⟩
  unfold denial at *
  grind

theorem limits (w i : Prop) : (participant «rabbi-meir» = true) ∧
    ((denial «abaye» w True i ∧ denial «abaye» w False i) ↔ w ∧ i) := by
  refine ⟨by decide, ?_⟩
  unfold denial at *
  grind

end Talmud.TestimonyIntent
