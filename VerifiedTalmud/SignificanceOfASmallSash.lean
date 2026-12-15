import VerifiedTalmud.Catalog
/-! 19a:7–8. Test the reconciliation with Rabbi Yehuda son of Rabbi Hiyya in a place where vestments are not worn. Represent meeting the usual size threshold by the first input. The reconciliation leaves the stated disagreement with Rabbi Yohanan intact. -/
namespace Talmud.SignificanceOfASmallSash
open Catalog

def paragraph7 : List String := ["אדרבי", "יוחנן", "ודאי", "פליגא", "אדר'", "יהודה", "בריה", "דרבי", "חייא", "מי", "לימא", "דפליגא"]
def paragraph8 : List String := ["שאני", "צילצול", "קטן", "דחשיב"]

def words : List String := paragraph7 ++ paragraph8
abbrev garment (large significant : Bool) := large || significant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["אדרבי", "יוחנן"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 4).take 5 = ["אדר'", "יהודה", "בריה", "דרבי", "חייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 0).take 12 = ["אדרבי", "יוחנן", "ודאי", "פליגא", "אדר'", "יהודה", "בריה", "דרבי", "חייא", "מי", "לימא", "דפליגא"] ∧
     (words.drop 12).take 4 = ["שאני", "צילצול", "קטן", "דחשיב"]) ∧
    (garment false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 12).take 4 = ["שאני", "צילצול", "קטן", "דחשיב"]) ∧
    (garment l true ≠ garment l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SignificanceOfASmallSash
