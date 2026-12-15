import VerifiedTalmud.Catalog
/-! 62b:4–5. The flags mark that the wheat is burnt and that it is buried. Rav Ḥisda told him to burn it and bury it in the graves; both are needed. The flags are as before. The ashes might be used as fertilizer, so burning without burial is not enough. -/
namespace Talmud.WheatPaidForGentileWineIsBurnedAndBuried
open Catalog

def paragraph4 : List String := ["תא", "שמע", "דההוא", "גברא", "דאגר", "ארביה", "לסתם", "יינן", "יהבו", "ליה", "חיטי", "באגרא", "אתא", "לקמיה", "דרב", "חסדא", "א\"ל", "זיל", "קלינהו", "וקברינהו", "בקברי"]
def paragraph5 : List String := ["ולימא", "ליה", "בדרינהו", "אתו", "בהו", "לידי", "תקלה", "וליקלינהו", "וליבדרינהו", "דלמא", "מזבלי", "בהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev properDisposal (burnt buried : Bool) : Bool := burnt && buried

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 13).take 3 = ["לקמיה", "דרב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 17).take 4 = ["זיל", "קלינהו", "וקברינהו", "בקברי"]) ∧
    (properDisposal b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 28).take 5 = ["וליקלינהו", "וליבדרינהו", "דלמא", "מזבלי", "בהו"]) ∧
    (properDisposal b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WheatPaidForGentileWineIsBurnedAndBuried
