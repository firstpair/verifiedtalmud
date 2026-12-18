import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 41a:8–10. The first flag marks fringes on the fold, the second that the fold was fastened. An unfastened fold is not the corner the Torah means. Rabba bar Huna is taken as Rabba bar Rav Huna (identification assumed). The flags mark the view that fringes are an obligation of the garment, that he owns it, and that he wears it. On that view an owned cloak needs fringes even when not worn. -/
namespace Talmud.FringesAtTheFold
open Catalog

def paragraph8 : List String := ["רבה", "בר", "הונא", "איקלע", "לבי", "רבא", "בר", "רב", "נחמן", "חזייה", "דהוה", "מיכסי", "טלית", "כפולה", "ורמי", "ליה", "חוטי", "עילוי", "כפילא", "איפשיטא", "ואתא", "חוטא", "וקם", "להדי", "רישיה"]
def paragraph9 : List String := ["אמר", "ליה", "לאו", "היינו", "כנף", "דכתב", "רחמנא", "באורייתא", "אתא", "שדייה", "איכסי", "גלימא", "אחריתי"]
def paragraph10 : List String := ["אמר", "ליה", "מי", "סברת", "חובת", "גברא", "הוא", "חובת", "טלית", "הוא", "זיל", "רמי", "לה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev cornerValid (atFold fastened : Bool) : Bool := !atFold || fastened
abbrev obliged (garmentView owned worn : Bool) : Bool := if garmentView then owned else worn

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["רבה", "בר", "הונא", "איקלע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-b-rav-nahman» then decide ((paragraph8.drop 5).take 4 = ["רבא", "בר", "רב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rava-b-rav-nahman» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 27).take 5 = ["לאו", "היינו", "כנף", "דכתב", "רחמנא"]) ∧
    (cornerValid true false = false ∧ cornerValid false s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w o : Bool) :
    (participant «rava-b-rav-nahman» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 45).take 6 = ["חובת", "טלית", "הוא", "זיל", "רמי", "לה"]) ∧
    (obliged true true w = true ∧ obliged false o false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.FringesAtTheFold
