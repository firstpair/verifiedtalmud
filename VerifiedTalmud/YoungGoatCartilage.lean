import VerifiedTalmud.Catalog
/-! 84a:3–4. Eaten. Contradiction. -/
namespace Talmud.YoungGoatCartilage
open Catalog

def paragraph3 : List String := ["מתני׳", "כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך", "וראשי", "כנפים", "והסחוסים:"]
def paragraph4 : List String := ["גמ׳", "רבה", "רמי", "תנן", "כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך", "ושאינו", "נאכל", "לא", "אימא", "סיפא", "ראשי", "כנפים", "והסחוסים", "והא", "הני", "לא", "מתאכלי", "בשור", "הגדול"]

def words : List String := paragraph3 ++ paragraph4
abbrev eaten4837 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 2 = ["רבה", "רמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 7 = ["כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך"]) ∧
    (eaten4837 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 3 = ["רבה", "רמי", "תנן"]) ∧
    (eaten4837 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoungGoatCartilage
