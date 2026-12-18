import VerifiedTalmud.Catalog
/-! 26a:17. The flag says whether the person is a gentile or a shepherd of small cattle. One does not raise them from a pit. -/
namespace Talmud.NeitherRaisedNorLowered
open Catalog

def words : List String := ["תני", "רבי", "אבהו", "קמיה", "דר'", "יוחנן", "העובדי", "כוכבים", "ורועי", "בהמה", "דקה", "לא", "מעלין"]

abbrev raise2419 (gentileOrShepherd : Bool) : Bool := !gentileOrShepherd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["תני", "רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["קמיה", "דר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["העובדי", "כוכבים", "ורועי", "בהמה", "דקה"]) ∧
    (raise2419 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 2 = ["לא", "מעלין"]) ∧
    (raise2419 true = false ∧ raise2419 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherRaisedNorLowered
