import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SaltedFish
open Catalog
set_option autoImplicit false

def fish (p : Person) (r d a : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r → a) ∧ (d → ¬a))

def attribution4 : List String := ["אמר", "רב", "אסי", "אמר", "רב", "דגים", "קטנים", "מלוחים", "אין", "בהן", "משום", "בישולי", "עובדי", "כוכבים", "אמר", "רב", "יוסף", "אם", "צלאן", "עובד", "כוכבים", "סומך", "ישראל", "עליהם", "משום", "עירובי", "תבשילין", "ואי", "עבדינהו", "עובד", "כוכבים", "כסא", "דהרסנא", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution4.drop 1).take 2 = ["רב", "אסי"]) else
  if p = «rav» then decide ((attribution4.drop 3).take 3 = ["אמר", "רב", "דגים"]) else
  false

theorem classification (r d a : Prop) (x : fish «rav-yosef-b-chiyya» r d a) : (participant «rav-assi» = true ∧
     participant «rav» = true) ∧
    (¬(r ∧ d) ∧ (d → ¬a)) := by
  refine ⟨by decide, ?_⟩
  unfold fish at *
  grind

theorem uncertainty (r d : Prop) : (participant «rav-assi» = true ∧
     participant «rav» = true) ∧
    ((fish «rav-yosef-b-chiyya» r d True ∧ fish «rav-yosef-b-chiyya» r d False) ↔ ¬r ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold fish at *
  grind

end Talmud.SaltedFish
