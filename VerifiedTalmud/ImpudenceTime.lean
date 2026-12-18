import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImpudenceTime
open Catalog
set_option autoImplicit false

def timing (p : Person) (i a z : Prop) := p=«rav-nachman-b-yaakov» ∧ ((i → a) ∧ (i → z))

def attribution8 : List String := ["אמר", "רב", "סלא", "אמר", "רב", "המנונא", "אין", "הגשמים", "נעצרין", "אלא", "בשביל", "עזי", "פנים", "שנאמר", "(ירמיהו", "ג,", "ג)", "וימנעו", "רביבים", "ומלקוש", "לא", "היה", "ומצח", "אשה", "זונה", "היה", "לך", "וגו'", "ואמר", "רב", "סלא", "אמר", "רב", "המנונא", "כל", "אדם", "שיש", "לו", "עזות", "פנים", "סוף", "נכשל", "בעבירה", "שנאמר", "ומצח", "אשה", "זונה", "היה", "לך", "רב", "נחמן", "אמר", "בידוע", "שנכשל", "בעבירה", "שנאמר", "היה", "לך", "ולא", "נאמר", "יהיה", "לך"]

def participant (p : Person) : Bool :=
  if p = «rav-salla» then decide ((attribution8.drop 0).take 3 = ["אמר", "רב", "סלא"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution8.drop 5).take 2 = ["המנונא", "אין"]) else
  if p = «jeremiah» then decide ((attribution8.drop 14).take 3 = ["(ירמיהו", "ג,", "ג)"]) else
  false

theorem both (i a f : Prop) (h : timing «rav-nachman-b-yaakov» i a f) (x : i) : (participant «rav-salla» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «jeremiah» = true) ∧
    (a ∧ f) := by
  refine ⟨by decide, ?_⟩
  unfold timing at *
  grind

theorem independence (a f : Prop) : (participant «rav-salla» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «jeremiah» = true) ∧
    ((timing «rav-nachman-b-yaakov» True a f ↔ a) ↔ (a → f)) := by
  refine ⟨by decide, ?_⟩
  unfold timing at *
  grind

end Talmud.ImpudenceTime
