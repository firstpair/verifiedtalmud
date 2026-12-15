import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100b:17. The beer belonged to the orphan Rav Mesharshiyya bar Ḥilkai. The flags mark a risk of souring and a cash sale at the Festival; holding it is worthwhile when it brings cash. Rav Kahana, who held it, is not named because the catalog does not settle which Rav Kahana. Even if it sours a little, at the Festival it sells for ready money, so waiting is worthwhile whatever the risk. -/
namespace Talmud.BeerHeldUntilTheFestival
open Catalog

def words : List String := ["רב", "כהנא", "הוה", "בידיה", "שכרא", "דרב", "משרשיא", "בר", "חילקאי", "יתמא", "שהייה", "עד", "ריגלא", "אמר", "אע\"ג", "דנפל", "ביה", "איצצתא", "מייתי", "זוזא", "חריפא"]

abbrev worthWaiting (mightSour paysCash : Bool) : Bool := paysCash || !mightSour
abbrev owner : Person := «rav-mesharshiya-b-hilkai»

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya-b-hilkai» then decide ((words.drop 5).take 4 = ["דרב", "משרשיא", "בר", "חילקאי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya-b-hilkai» = true ∧
     (words.drop 10).take 3 = ["שהייה", "עד", "ריגלא"]) ∧
    (owner = «rav-mesharshiya-b-hilkai» ∧ worthWaiting true true = true ∧ worthWaiting true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-mesharshiya-b-hilkai» = true ∧
     (words.drop 15).take 6 = ["דנפל", "ביה", "איצצתא", "מייתי", "זוזא", "חריפא"]) ∧
    (worthWaiting s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeerHeldUntilTheFestival
