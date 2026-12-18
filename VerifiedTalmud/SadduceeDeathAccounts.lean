import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:5. Measure the delay in days from his leaving the sanctuary. The first account has a positive delay and the second none. Let x be the actual delay under one of the two accounts. -/
namespace Talmud.SadduceeDeathAccounts
open Catalog

def words : List String := ["אמרו", "לא", "היו", "ימים", "מועטין", "עד", "שמת", "והוטל", "באשפה", "והיו", "תולעין", "יוצאין", "מחוטמו", "ויש", "אומרים", "ביציאתו", "ניגף", "דתני", "רבי", "חייא", "כמין", "קול", "נשמע", "בעזרה", "שבא", "מלאך", "וחבטו", "על", "פניו", "ונכנסו", "אחיו", "הכהנים", "ומצאו", "ככף", "רגל", "עגל", "בין", "כתפיו", "שנאמר", "(יחזקאל", "א,", "ז)", "ורגליהם", "רגל", "ישרה", "וכף", "רגליהם", "ככף", "רגל", "עגל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 1 = ["חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 39).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (d e : Nat) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 6 = ["לא", "היו", "ימים", "מועטין", "עד", "שמת"]) ∧
    (0 < d → e = 0 → e < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x d e : Nat) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 4 = ["ויש", "אומרים", "ביציאתו", "ניגף"] ∧
     (words.drop 17).take 3 = ["דתני", "רבי", "חייא"]) ∧
    ((x = d ∨ x = e) → 0 < d → e = 0 → (x = 0 ↔ x = e))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SadduceeDeathAccounts
