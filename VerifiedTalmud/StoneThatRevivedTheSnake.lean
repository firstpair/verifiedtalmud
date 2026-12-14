import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74b:1–2. The first flag marks that its head was cut off; the second that the precious stone was hung on it. The companion hung the stone on it and it lived; later salted birds touched by the stone flew off with it. -/
namespace Talmud.StoneThatRevivedTheSnake
open Catalog

def paragraph1 : List String := ["בר", "אמוראי", "לאתויה", "ורגש", "ובעי", "לשמטיה", "לאטמיה", "ושדא", "זיקא", "דחלא", "ונחת", "נפק", "בת", "קלא", "אמר", "לן", "מאי", "אית", "לכו", "בהדי", "קרטליתא", "דדביתהו", "דר\"ח", "בן", "דוסא", "דעתידה", "דשדיא", "תכלתא", "בה", "לצדיקי", "לעלמא", "דאתי"]
def paragraph2 : List String := ["רב", "יהודה", "הינדוא", "משתעי", "זימנא", "חדא", "הוה", "אזלינן", "בספינתא", "וחזינן", "ההוא", "אבן", "טבא", "דהוה", "הדיר", "לה", "תנינא", "נחית", "בר", "אמוראי", "לאתויה", "אתא", "תנינא", "קא", "בעי", "למבלע", "לה", "לספינתא", "אתא", "פישקנצא", "פסקיה", "לרישיה", "אתהפיכו", "מיא", "והוו", "דמא", "אתא", "תנינא", "חבריה", "שקליה", "ותליה", "ליה", "וחיה", "הדר", "אתא", "קא", "בעי", "בלעא", "לספינתא", "הדר", "אתא", "ציפרא", "פסקיה", "לרישיה", "שקלוה", "לההיא", "אבן", "טבא", "שדיוה", "לספינתא", "הוה", "הני", "ציפרי", "מליחי", "בהדן", "אותבינהו", "עלייהו", "שקלוה", "ופרחו", "להו", "בהדה"]

def words : List String := paragraph1 ++ paragraph2
abbrev aliveAfter (headCut stoneApplied : Bool) := !headCut || stoneApplied

def inPassage (p : Person) : Bool :=
  if p = «rav-yehuda-hindua» then decide ((words.drop 33).take 2 = ["יהודה", "הינדוא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehuda-hindua» = true ∧
     (words.drop 62).take 2 = ["פסקיה", "לרישיה"]) ∧
    (aliveAfter true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehuda-hindua» = true ∧
     (words.drop 71).take 4 = ["שקליה", "ותליה", "ליה", "וחיה"]) ∧
    (aliveAfter true true = true ∧ aliveAfter false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneThatRevivedTheSnake
