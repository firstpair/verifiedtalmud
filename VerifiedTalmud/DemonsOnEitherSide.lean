import VerifiedTalmud.Catalog
/-! 6a:3–4. A thousand stand on the left and ten thousand on the right. Compare one person with those Rav Huna counts around him. -/
namespace Talmud.DemonsOnEitherSide
open Catalog

def paragraph3 : List String := ["אמר", "אביי", "אינהו", "נפישי", "מינן", "וקיימי", "עלן", "כי", "כסלא", "לאוגיא"]
def paragraph4 : List String := ["אמר", "רב", "הונא", "כל", "חד", "וחד", "מינן", "אלפא", "משמאליה", "ורבבתא", "מימיניה"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (l r : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 17).take 4 = ["אלפא", "משמאליה", "ורבבתא", "מימיניה"]) ∧
    (l = 1000 → r = 10000 → l + r = 11000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d h : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 3 = ["אינהו", "נפישי", "מינן"]) ∧
    (d = 11000 → h = 1 → h < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DemonsOnEitherSide
