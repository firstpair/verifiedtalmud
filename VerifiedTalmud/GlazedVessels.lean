import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:11–12. The flags mark green glaze and cracks. Mareimar permits all three colours. -/
namespace Talmud.GlazedVessels
open Catalog

def paragraph11 : List String := ["א\"ר", "זביד", "האי", "מאני", "דקוניא", "חיורא", "ואוכמא", "שרי", "ירוקא", "אסור", "משום", "דמיצריף", "ואי", "אית", "בהו", "קרטופני", "כולהו", "אסירי", "דרש", "מרימר", "קוניא", "בין", "אוכמא", "בין", "חיורא", "בין", "ירוקא", "שרי"]
def paragraph12 : List String := ["מאי", "שנא", "מחמץ", "בפסח", "דבעו", "מיניה", "ממרימר", "הני", "מאני", "דקוניא", "מהו", "לאשתמושי", "בהו", "בפיסחא", "ירוקא", "לא", "תיבעי", "לך", "דמצרפי", "ובלעי", "ואסירי", "כי", "תיבעי", "לך", "חיורי", "ואוכמי", "מאי"]

def words : List String := paragraph11 ++ paragraph12
abbrev zevidRule (green cracked : Bool) := !green && !cracked
abbrev mareimarRule (_green : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 19).take 1 = ["מרימר"]) else
  if p = «rav-zevid» then decide ((words.drop 1).take 1 = ["זביד"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 5).take 5 = ["חיורא", "ואוכמא", "שרי", "ירוקא", "אסור"] ∧
     (words.drop 12).take 6 = ["ואי", "אית", "בהו", "קרטופני", "כולהו", "אסירי"]) ∧
    (zevidRule g c = true ↔ g = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 21).take 7 = ["בין", "אוכמא", "בין", "חיורא", "בין", "ירוקא", "שרי"]) ∧
    (zevidRule g false ≠ mareimarRule g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GlazedVessels
