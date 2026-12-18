import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11b:13. The flags record that it was set up and that it was pulled out. Removal ends the arrangement whether or not it had been set up. -/
namespace Talmud.ExilarchReedsRemoved
open Catalog

def words : List String := ["אזל", "רב", "נחמן", "ועבד", "עובדא", "בי", "ריש", "גלותא", "כשמעתיה", "א\"ל", "רב", "ששת", "לשמעיה", "רב", "גדא", "זיל", "שלוף", "שדינהו", "אזל", "שלף", "שדינהו", "אשכחוהו", "דבי", "ריש", "גלותא", "חבשוהו", "אזל", "רב", "ששת", "קם", "אבבא", "א\"ל", "גדא", "פוק", "תא", "נפק", "ואתא"]

abbrev standing (installed removed : Bool) := installed && !removed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 11).take 1 = ["ששת"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-gada» then decide ((words.drop 13).take 2 = ["רב", "גדא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-gada» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 6 = ["ועבד", "עובדא", "בי", "ריש", "גלותא", "כשמעתיה"]) ∧
    (standing true r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    (participant «rav-gada» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 6 = ["זיל", "שלוף", "שדינהו", "אזל", "שלף", "שדינהו"]) ∧
    (standing i true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ExilarchReedsRemoved
