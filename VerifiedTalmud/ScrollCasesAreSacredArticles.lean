import VerifiedTalmud.Catalog
/-! 26b:12. The flags mark that the item holds Torah scrolls and that it is made only to guard them. Rava: they are articles of sanctity and are interred, even though one might say they serve only as guards. Rava; the model names him. -/
namespace Talmud.ScrollCasesAreSacredArticles
open Catalog

def words : List String := ["ואמר", "רבא", "הני", "זבילי", "דחומשי", "וקמטרי", "דספרי", "תשמיש", "קדושה", "נינהו", "ונגנזין", "פשיטא", "מהו", "דתימא", "הני", "לאו", "לכבוד", "עבידן", "לנטורי", "בעלמא", "עבידי", "קמ\"ל"]

abbrev sacredArticle (holdsTorah onlyToGuard : Bool) : Bool := holdsTorah && (onlyToGuard || !onlyToGuard)
abbrev ruler : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["תשמיש", "קדושה", "נינהו", "ונגנזין"]) ∧
    (sacredArticle true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבא", "הני", "זבילי", "דחומשי"]) ∧
    (ruler = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollCasesAreSacredArticles
