import VerifiedTalmud.Catalog
/-! 46b:6–7. Couches are numbered from the upper one. The greatest takes the middle, the second is above him and the third below him. Rav Sheshet raised the difficulty; the Exilarch answered that the Persians communicate by gestures. -/
namespace Talmud.PersianReclining
open Catalog

def paragraph6 : List String := ["א\"ל", "ריש", "גלותא", "לרב", "ששת", "אע\"ג", "דרבנן", "קשישי", "אתון", "פרסאי", "בצרכי", "סעודה", "בקיאי", "מינייכו", "בזמן", "שהן", "שתי", "מטות", "גדול", "מסב", "בראש", "ושני", "לו", "למעלה", "הימנו", "ובזמן", "שהם", "שלש", "גדול", "מסב", "באמצע", "שני", "לו", "למעלה", "הימנו", "שלישי", "לו", "למטה", "הימנו"]
def paragraph7 : List String := ["אמר", "ליה", "וכי", "בעי", "אשתעויי", "בהדיה", "מתריץ", "תרוצי", "ויתיב", "ומשתעי", "בהדיה", "א\"ל", "שאני", "פרסאי", "דמחוי", "ליה", "במחוג"]

def words : List String := paragraph6 ++ paragraph7
def couch (couches rank : Nat) : Nat := if couches = 3 then (if rank = 1 then 2 else if rank = 2 then 1 else 3) else rank
abbrev mustSitUp (speaksToSecond usesGestures : Bool) := speaksToSecond && !usesGestures

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 28).take 3 = ["גדול", "מסב", "באמצע"]) ∧
    (couch 3 1 = 2 ∧ couch 3 2 = 1 ∧ couch 3 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 51).take 5 = ["שאני", "פרסאי", "דמחוי", "ליה", "במחוג"]) ∧
    (mustSitUp true g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PersianReclining
