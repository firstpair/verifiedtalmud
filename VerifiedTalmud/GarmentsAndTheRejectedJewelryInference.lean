import VerifiedTalmud.Catalog
/-! 8b:4–5. Count either substituting another garment if black is flattering or removing jewelry. The actual rule does not retain jewelry. The counterfactual retains jewelry for its supposed effect by contrast. Compare the need for at least one change under each reading. -/
namespace Talmud.GarmentsAndTheRejectedJewelryInference
open Catalog

def paragraph4 : List String := ["היתה", "מכוסה", "לבנים", "וכו'", "תנא", "אם", "היו", "שחורים", "נאים", "לה", "מכסין", "אותה", "בגדים", "מכוערים"]
def paragraph5 : List String := ["היו", "עליה", "כלי", "זהב", "וכו'", "פשיטא", "השתא", "נוולי", "מנוויל", "לה", "הני", "מיבעיא", "מהו", "דתימא", "בהני", "אית", "לה", "בזיון", "טפי", "כדאמרי", "אינשי", "שליח", "ערטיל", "וסיים", "מסאני", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev change1976 (blackBecomes jewelry retain : Bool) := blackBecomes || (jewelry && !retain)

theorem textualCase (b j : Bool) :
    ((words.drop 5).take 9 = ["אם", "היו", "שחורים", "נאים", "לה", "מכסין", "אותה", "בגדים", "מכוערים"]) ∧
    (change1976 b j false = false ↔ b = false ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases j <;> decide

theorem consequence (b j : Bool) :
    ((words.drop 14).take 5 = ["היו", "עליה", "כלי", "זהב", "וכו'"] ∧
     (words.drop 26).take 7 = ["מהו", "דתימא", "בהני", "אית", "לה", "בזיון", "טפי"] ∧
     (words.drop 39).take 1 = ["קמ\"ל"]) ∧
    (change1976 b j false ≠ change1976 b j true ↔ b = false ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases j <;> decide

end Talmud.GarmentsAndTheRejectedJewelryInference
