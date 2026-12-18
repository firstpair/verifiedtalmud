import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 80a:1–2. The flags record urinating and forming an arch. Rav Yosef links a tradition he had heard to this case. -/
namespace Talmud.BornDefectiveSign
open Catalog

def paragraph1 : List String := ["שלא", "ראה", "שעה", "אחת", "בכשרותו", "מנא", "ידעינן", "אמר", "אביי", "כל", "המטיל", "מים", "ואינו", "עושה", "כיפה"]
def paragraph2 : List String := ["ממאי", "הואי", "דאפיה", "אימיה", "בטיהרא", "ושתיא", "שיכרא", "מרקא", "אמר", "רב", "יוסף", "היינו", "דשמענא", "לאמי", "דאמר", "כל", "שממעי", "אמו", "לקוי", "ולא", "ידענא", "מאי", "ניהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev sign (urinates arch : Bool) := urinates && !arch

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 1 = ["יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((paragraph2.drop 13).take 1 = ["לאמי"]) else
  false

theorem textualCase (u a : Bool) :
    (participant «rabbi-ammi» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 6 = ["כל", "המטיל", "מים", "ואינו", "עושה", "כיפה"]) ∧
    (sign u a = true ↔ u = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

theorem consequence (u : Bool) :
    (participant «rabbi-ammi» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 30).take 4 = ["כל", "שממעי", "אמו", "לקוי"]) ∧
    (sign u true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BornDefectiveSign
