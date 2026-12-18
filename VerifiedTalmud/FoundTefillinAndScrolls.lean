import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29b:8–9. Shmuel rules so for tefillin found in the market. Abaye says tefillin are readily available from the house of bar Ḥavu and scrolls are not. -/
namespace Talmud.FoundTefillinAndScrolls
open Catalog

def paragraph8 : List String := ["גמ׳", "אמר", "שמואל", "המוצא", "תפילין", "בשוק", "שם", "דמיהן", "ומניחן", "לאלתר"]
def paragraph9 : List String := ["מתיב", "רבינא", "מצא", "ספרים", "קורא", "בהן", "אחד", "לשלשים", "יום", "ואם", "אינו", "יודע", "לקרות", "גוללן", "גוללן", "אין", "שם", "דמיהן", "ומניחן", "לא", "אמר", "אביי", "תפילין", "בי", "בר", "חבו", "משכח", "שכיחי", "ספרים", "לא", "שכיחי"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayAssessAndUse (readilyAvailable : Bool) := readilyAvailable

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph9.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["שם", "דמיהן", "ומניחן", "לאלתר"]) ∧
    (mayAssessAndUse r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 3 = ["ספרים", "לא", "שכיחי"]) ∧
    (mayAssessAndUse false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundTefillinAndScrolls
