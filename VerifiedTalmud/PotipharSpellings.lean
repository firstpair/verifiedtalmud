import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13b:11–12. Count the letters of the written form and of the proposed reading, four and five. Count the letters of the two spellings quoted, six and seven. Rav’s explanation of the change is not modeled. -/
namespace Talmud.PotipharSpellings
open Catalog

def paragraph11 : List String := ["(בראשית", "לט,", "א)", "ויוסף", "הורד", "מצרימה", "א\"ר", "אלעזר", "אל", "תיקרי", "הורד", "אלא", "הוריד", "שהוריד", "איצטגניני", "פרעה", "מגדולתן"]
def paragraph12 : List String := ["ויקנהו", "פוטיפר", "סריס", "פרעה", "אמר", "רב", "שקנאו", "לעצמו", "(בא", "גבריאל", "וסירסו)", "בא", "גבריאל", "ופירעו", "מעיקרא", "כתיב", "פוטיפר", "ולבסוף", "פוטיפרע"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 3).take 1 = ["ויוסף"]) else
  if p = «rav» then decide ((words.drop 21).take 3 = ["אמר", "רב", "שקנאו"]) else
  if p = «potiphar» then decide ((words.drop 18).take 1 = ["פוטיפר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph11.drop 7).take 1 = ["אלעזר"]) else
  if p = «pharaoh» then decide ((paragraph11.drop 15).take 1 = ["פרעה"]) else
  if p = «gabriel» then decide ((paragraph12.drop 12).take 2 = ["גבריאל", "ופירעו"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «pharaoh» = true ∧
     participant «gabriel» = true) ∧
    ((inPassage «joseph» = true ∧
     inPassage «rav» = true ∧
     inPassage «potiphar» = true ∧
     (words.drop 8).take 5 = ["אל", "תיקרי", "הורד", "אלא", "הוריד"]) ∧
    (a = 4 → b = 5 → b = a + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «pharaoh» = true ∧
     participant «gabriel» = true) ∧
    ((inPassage «joseph» = true ∧
     inPassage «rav» = true ∧
     inPassage «potiphar» = true ∧
     (words.drop 31).take 5 = ["מעיקרא", "כתיב", "פוטיפר", "ולבסוף", "פוטיפרע"]) ∧
    (a = 6 → b = 7 → b = a + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PotipharSpellings
