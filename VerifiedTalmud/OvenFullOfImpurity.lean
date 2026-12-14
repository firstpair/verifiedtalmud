import VerifiedTalmud.Catalog
/-! 138b:15–16. Degree 1 is first-degree impurity, 2 second-degree. If the oven is viewed as full of impurity, the bread inside is first-degree. Rav Adda bar Ahava is not named: the catalog has two such entries. We do not view it so; the bread is second-degree. -/
namespace Talmud.OvenFullOfImpurity
open Catalog

def paragraph15 : List String := ["מסתפקא", "להו", "הא", "דאמר", "ליה", "רב", "אדא", "בר", "אהבה", "לרבא", "ליחזייה", "האי", "תנורא", "כמאן", "דמלי", "טומאה", "ותיהוי", "פת", "ראשונה"]
def paragraph16 : List String := ["א\"ל", "לא", "אמרינן", "ליחזייה", "האי", "תנורא", "כמאן", "דמלי", "טומאה", "דתניא", "יכול", "יהו", "כל", "הכלים", "מיטמאין", "באויר", "כלי", "חרס", "ת\"ל", "כל", "אשר", "בתוכו", "יטמא", "מכל", "האוכל", "אשר", "יאכל", "אוכלין", "מטמאין", "באויר", "כלי", "חרס", "ואין", "כלים", "מטמאין", "באויר", "כלי", "חרס"]

def words : List String := paragraph15 ++ paragraph16
abbrev degree (viewFull : Bool) : Nat := if viewFull then 1 else 2
abbrev ruling (p : Person) : Nat := if p = «rava» then degree false else degree true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 2 = ["לרבא", "ליחזייה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["ליחזייה", "האי", "תנורא", "כמאן", "דמלי", "טומאה", "ותיהוי", "פת", "ראשונה"]) ∧
    (degree true = 1 ∧ ruling «rava» ≠ degree true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 20).take 8 = ["לא", "אמרינן", "ליחזייה", "האי", "תנורא", "כמאן", "דמלי", "טומאה"]) ∧
    (ruling «rava» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvenFullOfImpurity
