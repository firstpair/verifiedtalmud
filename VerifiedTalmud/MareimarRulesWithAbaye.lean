import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:6–7. Rava answers: like the dead of Harpania. The flags mark designation counting, as Abaye holds, and a garment woven for the dead. Ravina is not linked because the name has two bearers. Mareimar taught the halakha as Abaye; the Rabbis said as Rava, and the halakha follows Rava. -/
namespace Talmud.MareimarRulesWithAbaye
open Catalog

def paragraph6 : List String := ["א\"ל", "רבינא", "לרבא", "מי", "איכא", "דוכתא", "דרמו", "ביה", "מת", "וארגי", "בגד", "למת", "א\"ל", "אין", "כגון", "שכבי", "דהרפניא"]
def paragraph7 : List String := ["דרש", "מרימר", "הלכתא", "כוותי'", "דאביי", "ורבנן", "אמרי", "הלכתא", "כוותי'", "דרבא", "והלכתא", "כוותיה", "דרבא"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenBenefit (designationCounts wovenForDead : Bool) := designationCounts && wovenForDead
abbrev rulingFollows (p : Person) : Option Person := if p = «mareimar» then some «abaye» else none
abbrev finalRuling : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["א\"ל", "רבינא", "לרבא"]) else
  if p = «mareimar» then decide ((words.drop 17).take 3 = ["דרש", "מרימר", "הלכתא"]) else
  if p = «abaye» then decide ((words.drop 20).take 2 = ["כוותי'", "דאביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 9 = ["מי", "איכא", "דוכתא", "דרמו", "ביה", "מת", "וארגי", "בגד", "למת"]) ∧
    (forbiddenBenefit true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 8 = ["ורבנן", "אמרי", "הלכתא", "כוותי'", "דרבא", "והלכתא", "כוותיה", "דרבא"]) ∧
    (rulingFollows «mareimar» = some «abaye» ∧ finalRuling = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MareimarRulesWithAbaye
