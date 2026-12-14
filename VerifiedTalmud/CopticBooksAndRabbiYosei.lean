import VerifiedTalmud.Catalog
/-! 115b:1. They may disagree only over whether books in other languages may be read: the first tanna allows it, Rabbi Yosei does not. The flags are Rabbi Yosei’s view and that the book is in Hebrew. Rabbi Yosei against the tanna of the Coptic books. View 0 is that tanna, who rescues even books that may not be read; view 1 is Rabbi Yosei, who does not. The flag says the book may be read. -/
namespace Talmud.CopticBooksAndRabbiYosei
open Catalog

def words : List String := ["אילימא", "תנא", "קמא", "דרבי", "יוסי", "ודילמא", "בהא", "קמיפלגי", "מר", "סבר", "ניתנו", "לקרות", "בהן", "ומר", "סבר", "לא", "ניתנו", "לקרות", "בהן", "אלא", "רבי", "יוסי", "ותנא", "דגיפטית"]

abbrev readable (yoseiView inHebrew : Bool) : Bool := inHebrew || !yoseiView
abbrev rescued (view : Nat) (mayBeRead : Bool) : Bool := view = 0 || mayBeRead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 5 = ["אילימא", "תנא", "קמא", "דרבי", "יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 11 = ["מר", "סבר", "ניתנו", "לקרות", "בהן", "ומר", "סבר", "לא", "ניתנו", "לקרות", "בהן"]) ∧
    (readable false false = true ∧ readable true false = false ∧ readable y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 5 = ["אלא", "רבי", "יוסי", "ותנא", "דגיפטית"]) ∧
    (rescued 0 false = true ∧ rescued 1 false = false ∧ rescued 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CopticBooksAndRabbiYosei
