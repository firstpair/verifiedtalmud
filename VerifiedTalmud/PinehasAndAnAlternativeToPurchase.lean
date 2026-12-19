import VerifiedTalmud.Catalog
/-! 112a:9. Rav Pappa suggests another source for Pinehas’s land. For Abaye’s objection assume ordinary purchase reverts at Jubilee and a priestly allotment does not. Test the case without inheritance. Use only the three proposed routes. The possibility of a priestly allotment suffices to defeat uniqueness, without asserting that Pinehas actually received this field that way. -/
namespace Talmud.PinehasAndAnAlternativeToPurchase
open Catalog

def words : List String := ["אלא", "אימא", "דנפלה", "ליה", "משדה", "חרמים"]

def context112ap7 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ממאי", "דלמא", "לעולם", "אימא", "לך", "בעל", "לא", "ירית", "וקראי", "בסבת", "הבן", "כדשנינן", "ויאיר", "דזבין", "מיזבן", "ופנחס", "נמי", "דזבין", "מיזבן"]
def context112ap8 : List String := ["א\"ל", "פנחס", "דזבין", "מיזבן", "לא", "מצית", "אמרת", "דאם", "כן", "נמצאת", "שדה", "חוזרת", "ביובל", "ונמצא", "צדיק", "קבור", "בקבר", "שאינו", "שלו"]
def permanent (inherited dedicated _bought : Bool) := inherited || dedicated
def accounted (inherited dedicated bought : Bool) := bought || permanent inherited dedicated bought
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context112ap7.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((context112ap7.drop 4).take 1 = ["לאביי"]) else
  if p = «pinchas» then decide ((context112ap7.drop 20).take 1 = ["ופנחס"]) else
  false

theorem textualCase (grant : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 0).take 6 = ["אלא", "אימא", "דנפלה", "ליה", "משדה", "חרמים"]) ∧
    (((context112ap8.drop 9).take 4 = ["נמצאת", "שדה", "חוזרת", "ביובל"]) ∧ (accounted false false true = true ∧ permanent false false true = false ∧ permanent false grant false = grant)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases grant <;> decide

theorem consequence (grant : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 0).take 6 = ["אלא", "אימא", "דנפלה", "ליה", "משדה", "חרמים"]) ∧
    (((context112ap8.drop 9).take 4 = ["נמצאת", "שדה", "חוזרת", "ביובל"]) ∧ ((∀ inherited : Bool, permanent inherited grant false = true → inherited = true) ↔ grant = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases grant <;> decide

end Talmud.PinehasAndAnAlternativeToPurchase
