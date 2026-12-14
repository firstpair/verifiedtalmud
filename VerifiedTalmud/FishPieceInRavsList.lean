import VerifiedTalmud.Catalog
/-! 39b:3–4. Kind 0 is cheese, 1 meat, 2 a piece of fish without signs. In Rav’s list milk is taken out and the unmarked piece of fish put in: cheese needs one seal, the fish two. There are two kinds of meat, of animals and of fish, and Rav teaches that both need two seals. -/
namespace Talmud.FishPieceInRavsList
open Catalog

def paragraph3 : List String := ["ורב", "מ\"ש", "גבינה", "דלא", "טרח", "ומזייף", "חלב", "נמי", "לא", "טרח", "ומזייף", "אמר", "רב", "כהנא", "אפיק", "חלב", "ועייל", "חתיכת", "דג", "שאין", "בה", "סימן"]
def paragraph4 : List String := ["היינו", "בשר", "תרי", "גווני", "בשר"]

def words : List String := paragraph3 ++ paragraph4
abbrev seals (kind : Nat) : Nat := if kind = 0 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 14).take 8 = ["אפיק", "חלב", "ועייל", "חתיכת", "דג", "שאין", "בה", "סימן"]) ∧
    (seals 0 = 1 ∧ seals 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["היינו", "בשר", "תרי", "גווני", "בשר"]) ∧
    (seals 1 = 2 ∧ seals 2 = seals 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishPieceInRavsList
