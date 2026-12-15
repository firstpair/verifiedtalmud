import VerifiedTalmud.Catalog
/-! 62a:5–6. The coat of mail, the helmet and the leg armor each count once, three in all. Rav explains the kasda as a leather hat and the maggafayim as leg armor; the shiryon is explained without attribution. The flags mark the two items Rav explains. -/
namespace Talmud.HelmetAndGreavesOnShabbat
open Catalog

def paragraph5 : List String := ["ולא", "בשריון", "ולא", "בקסדא", "ולא", "במגפיים:"]
def paragraph6 : List String := ["שריון", "זרדא", "קסדא", "אמר", "רב", "סנוארתא", "מגפיים", "אמר", "רב", "פזמקי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev items (a b c : Nat) : Nat := a + b + c
abbrev ravCount (helmet greaves : Bool) : Nat := (if helmet then 1 else 0) + (if greaves then 1 else 0)
abbrev explainer : Person := «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["ולא", "בשריון", "ולא", "בקסדא", "ולא"]) ∧
    (a = 1 → b = 1 → c = 1 → items a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold items
  omega

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["קסדא", "אמר", "רב", "סנוארתא"]) ∧
    (explainer = «rav» ∧ ravCount true true = 2 ∧ ravCount true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HelmetAndGreavesOnShabbat
