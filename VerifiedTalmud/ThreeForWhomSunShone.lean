import VerifiedTalmud.Catalog
/-! 20a:5. Record the three names in the order given. Nakdimon’s case rests on tradition and Joshua’s on a verse, as the paragraph states. Filtering those leaves one name. -/
namespace Talmud.ThreeForWhomSunShone
open Catalog

def words : List String := ["תנו", "רבנן", "שלשה", "נקדמה", "להם", "חמה", "בעבורן", "משה", "ויהושע", "ונקדימון", "בן", "גוריון", "בשלמא", "נקדימון", "בן", "גוריון", "גמרא", "יהושע", "נמי", "קרא", "דכתיב", "(יהושע", "י,", "יג)", "וידם", "השמש", "וירח", "עמד", "וגו'", "אלא", "משה", "מנלן"]

abbrev listed : List Person := [«moses», «joshua», «nakdimon»]
abbrev hasSource (p : Person) : Bool := decide (p = «joshua») || decide (p = «nakdimon»)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 1 = ["משה"]) else
  if p = «joshua» then decide ((words.drop 8).take 1 = ["ויהושע"]) else
  if p = «nakdimon» then decide ((words.drop 9).take 3 = ["ונקדימון", "בן", "גוריון"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «nakdimon» = true ∧
     (words.drop 2).take 10 = ["שלשה", "נקדמה", "להם", "חמה", "בעבורן", "משה", "ויהושע", "ונקדימון", "בן", "גוריון"]) ∧
    (listed.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «nakdimon» = true ∧
     (words.drop 29).take 3 = ["אלא", "משה", "מנלן"]) ∧
    ((listed.filter fun p => !hasSource p) = [«moses»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeForWhomSunShone
