import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 71b:17–18. The first flag says flesh covers most of the height of the corona, the second that the issue arises at the end of the circumcision. The end is equated with the beginning: both invalidate alike. Flesh covering most of its height. -/
namespace Talmud.UncoveringTheCorona
open Catalog

def paragraph17 : List String := ["לאקושי", "סוף", "מילה", "לתחלת", "מילה", "מה", "תחלת", "מילה", "מעכבת", "אף", "סוף", "מילה", "מעכבין", "בו", "דתנן", "אלו", "הן", "ציצין", "המעכבין", "את", "המילה", "בשר", "החופה", "את", "[רוב]", "העטרה", "ואין", "אוכל", "בתרומה"]
def paragraph18 : List String := ["אמר", "רבינא", "ואיתימא", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "בשר", "החופה", "את", "רוב", "גובהה", "של", "עטרה"]

def words : List String := paragraph17 ++ paragraph18
abbrev blocks (coversMostHeight _endOfCircumcision : Bool) : Bool := coversMostHeight

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 32).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph18.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (a : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 9 = ["מה", "תחלת", "מילה", "מעכבת", "אף", "סוף", "מילה", "מעכבין", "בו"]) ∧
    (blocks a true = blocks a false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 7 = ["בשר", "החופה", "את", "רוב", "גובהה", "של", "עטרה"]) ∧
    (blocks true e = true ∧ blocks false e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.UncoveringTheCorona
