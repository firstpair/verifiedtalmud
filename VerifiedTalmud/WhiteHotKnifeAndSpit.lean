import VerifiedTalmud.Catalog
/-! 8a:1–2. Let c be the moment the edge cuts and b the moment the heat burns. The edge acts first. A true flag means the blow acts first, giving a boil. Otherwise the heat acts first, giving a burn. The question is which comes first. -/
namespace Talmud.WhiteHotKnifeAndSpit
open Catalog

def paragraph1 : List String := ["א\"ר", "זירא", "אמר", "שמואל", "ליבן", "סכין", "ושחט", "בה", "שחיטתו", "כשרה", "חידודה", "קודם", "לליבונה", "והאיכא", "צדדין", "בית", "השחיטה", "מירווח", "רווח"]
def paragraph2 : List String := ["איבעיא", "להו", "ליבן", "שפוד", "והכה", "בו", "משום", "שחין", "נדון", "או", "משום", "מכוה", "נדון"]

def words : List String := paragraph1 ++ paragraph2
abbrev asBoil (blowFirst : Bool) := blowFirst
abbrev asBurn (blowFirst : Bool) := !blowFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["זירא", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["אמר", "שמואל", "ליבן"]) else
  false

theorem textualCase (c b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["חידודה", "קודם", "לליבונה"]) ∧
    (c + 1 ≤ b → c < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 7 = ["משום", "שחין", "נדון", "או", "משום", "מכוה", "נדון"]) ∧
    (asBoil b ≠ asBurn b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhiteHotKnifeAndSpit
