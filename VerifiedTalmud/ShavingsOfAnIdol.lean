import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:10–11. A true flag marks an Israelite who planed the idol. The baraita permits the shavings both when he planed for his own need and for the idol’s. -/
namespace Talmud.ShavingsOfAnIdol
open Catalog

def paragraph10 : List String := ["גמ׳", "אותן", "שפאין", "מה", "תהא", "עליהן", "פליגי", "בה", "רב", "הונא", "(ור'", "חייא)", "בר", "רב", "חד", "אמר", "אסורין", "וחד", "אמר", "מותרין"]
def paragraph11 : List String := ["תניא", "כמ\"ד", "מותרין", "דתניא", "עובד", "כוכבים", "ששיפה", "עבודת", "כוכבים", "לצרכו", "היא", "ושפאיה", "מותרין", "לצרכה", "היא", "אסורה", "ושפאיה", "מותרין", "וישראל", "ששיפה", "עבודת", "כוכבים", "בין", "לצרכה", "בין", "לצרכו", "היא", "ושפאיה", "אסורין"]

def words : List String := paragraph10 ++ paragraph11
abbrev shavingsAllowed (israelite : Bool) := !israelite

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 1 = ["הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((paragraph10.drop 10).take 4 = ["(ור'", "חייא)", "בר", "רב"]) else
  false

theorem textualCase (i : Bool) :
    (participant «rav-hiyya-b-rav» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 38).take 11 = ["וישראל", "ששיפה", "עבודת", "כוכבים", "בין", "לצרכה", "בין", "לצרכו", "היא", "ושפאיה", "אסורין"]) ∧
    (shavingsAllowed i = false ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (participant «rav-hiyya-b-rav» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 24).take 14 = ["עובד", "כוכבים", "ששיפה", "עבודת", "כוכבים", "לצרכו", "היא", "ושפאיה", "מותרין", "לצרכה", "היא", "אסורה", "ושפאיה", "מותרין"]) ∧
    (shavingsAllowed false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShavingsOfAnIdol
