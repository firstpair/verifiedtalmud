import VerifiedTalmud.Catalog
/-! 86a:6–7. In the proposed limited inference, the first coordinate records prohibition and the second the stronger divine sanction. The stronger sanction is added while prohibition remains common to both stages. -/
namespace Talmud.YoseiAndTheAdditionalTitheInference
open Catalog

def paragraph6 : List String := ["ואי", "מהתם", "הוה", "אמינא", "ללאו", "אבל", "מיתה", "לא", "קמ\"ל"]
def paragraph7 : List String := ["לישנא", "אחרינא", "מעשר", "ראשון", "דטביל", "מדרבי", "יוסי", "נפקא", "אי", "מההיא", "ה\"א", "ללאו", "אבל", "מיתה", "לא", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7
abbrev conclusion (additional : Bool) := (true,additional)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["מדרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 6 = ["מעשר", "ראשון", "דטביל", "מדרבי", "יוסי", "נפקא"] ∧
     (words.drop 17).take 7 = ["אי", "מההיא", "ה\"א", "ללאו", "אבל", "מיתה", "לא"]) ∧
    (conclusion false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["ללאו", "אבל", "מיתה", "לא", "קמ\"ל"]) ∧
    ((conclusion true).1 = (conclusion false).1 ∧ (conclusion true).2 ≠ (conclusion false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseiAndTheAdditionalTitheInference
