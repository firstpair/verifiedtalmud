import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChangedPresumption
open Catalog
set_option autoImplicit false

def mother (p : Person) (l m : Prop) := p=«rav-zera» ∧ (m ↔ l) ∨ p=«rabbah-b-nachmani» ∧ ¬m

def attribution4 : List String := ["גמ׳", "בחזקת", "מי", "ר'", "אילא", "אמר", "בחזקת", "יורשי", "האם", "ר'", "זירא", "אמר", "בחזקת", "יורשי", "הבן", "כי", "סליק", "רבי", "זירא", "קם", "בשיטתיה", "דרבי", "אילא", "קם", "רבה", "בשיטתיה", "דרבי", "זירא", "אמר", "רבי", "זירא", "שמע", "מינה", "אוירא", "דארץ", "ישראל", "מחכים"]
def attribution5 : List String := ["וטעמא", "מאי", "אמר", "אביי", "הואיל", "והוחזקה", "נחלה", "באותו", "שבט:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((attribution4.drop 3).take 2 = ["ר'", "אילא"]) else
  if p = «abaye» then decide ((attribution5.drop 3).take 1 = ["אביי"]) else
  false

theorem earlier (l m : Prop) : (participant «rabbi-ila-jerusalem» = true ∧
     participant «abaye» = true) ∧
    (mother «rav-zera» l m ∧ mother «rabbah-b-nachmani» l m ↔ ¬l ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-zera» ≠ «rabbah-b-nachmani» := by decide
  unfold mother at *
  grind

theorem reversal (l m : Prop) (x : mother «rav-zera» l m) : (participant «rabbi-ila-jerusalem» = true ∧
     participant «abaye» = true) ∧
    (mother «rav-zera» (¬l) (¬m) ∧ (¬mother «rabbah-b-nachmani» l m ↔ l)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-zera» ≠ «rabbah-b-nachmani» := by decide
  unfold mother at *
  grind

end Talmud.ChangedPresumption
