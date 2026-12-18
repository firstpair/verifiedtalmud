import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OpeningAfterConversion
open Catalog
set_option autoImplicit false

def first (p : Person) (_c j : Prop) := p=«rabbi-yose-hagelili» ∧ (¬j)

def attribution11 : List String := ["ת\"ש", "היו", "לו", "בנים", "בהיותו", "עובד", "כוכבים", "ונתגייר", "יש", "לו", "בכור", "לנחלה", "אמר", "רבינא", "ואיתימא", "רב", "אחא", "הא", "ודאי", "רבי", "יוסי", "הגלילי", "הוא", "דאמר", "פטר", "רחם", "בישראל", "עד", "שיפטרו", "רחם", "מישראל", "ויליף", "איהו", "מינה", "דידה"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution11.drop 13).take 1 = ["רבינא"]) else
  if p = «rav-aha» then decide ((attribution11.drop 14).take 3 = ["ואיתימא", "רב", "אחא"]) else
  false

theorem post (c j : Prop) (x : ¬j) : (participant «ravina-unspecified» = true ∧
     participant «rav-aha» = true) ∧
    ((first «rabbi-yose-hagelili» c j ∧ ¬(¬c ∧ ¬j)) ↔ c) := by
  refine ⟨by decide, ?_⟩
  unfold first at *
  grind

theorem prior (c j : Prop) : (participant «ravina-unspecified» = true ∧
     participant «rav-aha» = true) ∧
    ((¬ first «rabbi-yose-hagelili» c j ∧ ¬(¬c ∧ ¬j)) ↔ j) := by
  refine ⟨by decide, ?_⟩
  unfold first at *
  grind

end Talmud.OpeningAfterConversion
