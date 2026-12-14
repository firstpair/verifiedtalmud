import VerifiedTalmud.Catalog
/-! 97a:7–8. The second flag marks an animal found after the owner gained atonement with another. For Rabbi a lost animal goes to its death even when it is found before the atonement. -/
namespace Talmud.LostSinOfferingBeforeAtonement
open Catalog

def paragraph7 : List String := ["ואבוד", "מי", "משכחת", "לה", "והרי", "אבודה", "בשעת", "הפרשה", "לרבנן", "דלרעיה", "אזלא", "דתנן", "הפריש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות", "אחת", "מהן", "תקרב", "ושניה", "תמות", "דברי", "רבי", "וחכמים", "אומרים", "אין", "חטאת", "מתה", "אלא", "שנמצאת", "לאחר", "שנתכפרו", "בעלים", "הא", "קודם", "שנתכפרו", "בעלים", "רועה"]
def paragraph8 : List String := ["ואילו", "בפסח", "היכא", "דאבד", "ונמצא", "אחר", "חצות", "קודם", "שחיטה", "קרב", "שלמים", "שמואל", "כר'", "סבירא", "ליה", "דאמר", "אבודה", "למיתה", "אזלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev diesRabbi (lost : Bool) := lost
abbrev diesSages (lost foundAfterAtonement : Bool) := lost && foundAfterAtonement

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 56).take 1 = ["שמואל"]) else
  if p = «rabi» then decide ((words.drop 28).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 8 = ["אין", "חטאת", "מתה", "אלא", "שנמצאת", "לאחר", "שנתכפרו", "בעלים"]) ∧
    (diesSages true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 61).take 3 = ["אבודה", "למיתה", "אזלא"]) ∧
    (diesRabbi true = true ∧ diesSages true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostSinOfferingBeforeAtonement
