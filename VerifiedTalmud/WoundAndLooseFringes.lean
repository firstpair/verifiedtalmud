import VerifiedTalmud.Catalog
/-! 39b:1–3. The first flag says Rabba bar bar Ḥana’s view is followed, the second that the strings have loose ends. He reads “twisted cord” or “thread” as alternatives, so windings alone suffice. Rav requires loose thread as well, reading “twisted cords” as a count only; without loose ends the fringes do not suffice. -/
namespace Talmud.WoundAndLooseFringes
open Catalog

def paragraph1 : List String := ["וגדילא", "מיגדיל", "אמר", "רב", "יאי", "גלימא", "ולא", "יאי", "תכלתא", "רבה", "בר", "בר", "חנה", "אמר", "יאי", "גלימא", "ויאי", "תכלתא"]
def paragraph2 : List String := ["במאי", "קא", "מיפלגי", "רבה", "בר", "בר", "חנה", "סבר", "כתיב", "(דברים", "כב,", "יב)", "גדיל", "וכתיב", "(במדבר", "טו,", "לח)", "פתיל", "או", "גדיל", "או", "פתיל"]
def paragraph3 : List String := ["ורב", "סבר", "לעולם", "פתיל", "בעינן", "וההיא", "גדילים", "למניינא", "הוא", "דאתא", "גדיל", "שנים", "גדילים", "ארבעה", "עשה", "גדיל", "ופותליהו", "מתוכו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fringeValid (bbhView hasLoose : Bool) : Bool := bbhView || hasLoose

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יאי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 36).take 4 = ["או", "גדיל", "או", "פתיל"]) ∧
    (fringeValid true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 42).take 3 = ["לעולם", "פתיל", "בעינן"]) ∧
    (fringeValid false false = false ∧ fringeValid false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoundAndLooseFringes
