import VerifiedTalmud.Catalog
/-! 6a:6–7. The first flag marks lime poured over the stones and spread both ways, the second a plowman between them. Rav Pappa: with a plowman the lime is ascribed to his plowing and the ground between is pure; otherwise the lime between them is a marker and it is impure. The number counts the marked borders of a field. With one, two or three only those borders are impure and the field pure; with four the borders are pure and the whole field impure. The speaker, written א"ר אסי, may be Rav Asi or Rabbi Asi and is not linked. -/
namespace Talmud.LimeSpreadBetweenMarkers
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "הכא", "כשהסיד", "שפוך", "על", "ראשיהן", "ומרודה", "לכאן", "ולכאן", "אי", "איכא", "חורש", "ביניהן", "ביניהן", "טהור", "דאימור", "מחמת", "חורש", "הוא", "דאיקפל", "ואי", "לא", "סיד", "דביני", "ביני", "הוא", "וטמא"]
def paragraph7 : List String := ["א\"ר", "אסי", "מצר", "אחד", "מצוין", "הוא", "טמא", "וכל", "השדה", "כולה", "טהורה", "שנים", "הם", "טמאין", "וכל", "השדה", "כולה", "טהורה", "שלשה", "הם", "טמאין", "וכל", "השדה", "כולה", "טהורה", "ארבעה", "הן", "טהורין", "וכל", "השדה", "כולה", "טמאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev betweenImpure (limeSpread plowmanBetween : Bool) := limeSpread && !plowmanBetween
abbrev wholeFieldImpure (markedBorders : Nat) : Bool := 4 ≤ markedBorders

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 6 = ["אי", "איכא", "חורש", "ביניהן", "ביניהן", "טהור"]) ∧
    (betweenImpure true true = false ∧ betweenImpure true false = true ∧ betweenImpure false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 54).take 7 = ["ארבעה", "הן", "טהורין", "וכל", "השדה", "כולה", "טמאה"]) ∧
    (wholeFieldImpure 3 = false ∧ wholeFieldImpure 4 = true ∧ wholeFieldImpure 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimeSpreadBetweenMarkers
