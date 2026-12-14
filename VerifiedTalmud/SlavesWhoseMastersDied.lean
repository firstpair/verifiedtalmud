import VerifiedTalmud.Catalog
/-! 40a:13–14. View 1 is Ameimar’s statement and view 2 the report of Rav Dimi that Ravina follows. Ravina has namesakes and is not linked. The heirs of the first masters write the bill, and it must use the term of release. The law follows Ravina. -/
namespace Talmud.SlavesWhoseMastersDied
open Catalog

def paragraph13 : List String := ["ההוא", "דסקרתא", "דעבדי", "דאזדבן", "לעובד", "כוכבים", "כלו", "מרוותא", "בתראי", "אתו", "לקמיה", "דרבינא", "אמר", "להו", "זילו", "אהדרו", "אבני", "מרוותא", "קמאי", "ויכתבו", "לכו", "גיטא", "דחרותא", "אמרו", "ליה", "רבנן", "לרבינא", "והאמר", "אמימר", "המפקיר", "עבדו", "ומת", "אותו", "העבד", "אין", "לו", "תקנה"]
def paragraph14 : List String := ["אמר", "להו", "אנא", "כרב", "דימי", "סבירא", "לי", "אמרו", "ליה", "דרב", "דימי", "טעותא", "היא", "אמר", "להו", "מאי", "טעותא", "דלא", "אמרה", "בלשון", "שחרור", "הא", "אמרה", "בלשון", "שחרור", "הכי", "נמי", "והלכתא", "כרבינא"]

def words : List String := paragraph13 ++ paragraph14
abbrev hasRemedy (view : Nat) (masterDied : Bool) := view == 2 || !masterDied
abbrev valid (heirsWrite termOfRelease : Bool) := heirsWrite && termOfRelease

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 28).take 1 = ["אמימר"]) else
  if p = «rav-dimi» then decide ((words.drop 40).take 2 = ["כרב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 29).take 8 = ["המפקיר", "עבדו", "ומת", "אותו", "העבד", "אין", "לו", "תקנה"]) ∧
    (hasRemedy 1 true = false ∧ hasRemedy 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h t : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 52).take 12 = ["מאי", "טעותא", "דלא", "אמרה", "בלשון", "שחרור", "הא", "אמרה", "בלשון", "שחרור", "הכי", "נמי"]) ∧
    (valid h t = true ↔ (h = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.SlavesWhoseMastersDied
