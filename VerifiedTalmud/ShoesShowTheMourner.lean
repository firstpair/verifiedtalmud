import VerifiedTalmud.Catalog
/-! 24a:9. The flag says whether he wears shoes. His shoes show he is a mourner. -/
namespace Talmud.ShoesShowTheMourner
open Catalog

def words : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "שאין", "לו", "מנעלים", "ברגליו", "אבל", "יש", "לו", "מנעלים", "ברגליו", "מנעליו", "מוכיחין", "עליו"]

abbrev uncover2540 (wearsShoes : Bool) : Bool := !wearsShoes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["לא", "שנו", "אלא", "שאין", "לו", "מנעלים", "ברגליו"]) ∧
    (uncover2540 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["אבל", "יש", "לו", "מנעלים", "ברגליו", "מנעליו", "מוכיחין", "עליו"]) ∧
    (uncover2540 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShoesShowTheMourner
