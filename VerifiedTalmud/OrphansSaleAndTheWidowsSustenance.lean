import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 140a:3–4. The first flag says the estate is small, the second that the orphans sold first. What they sold is sold. Rabbi Asi is entered under the catalog’s rabbi-assi. The first flag says the widow has a right to sustenance, the second that she would lose it on remarrying. One side says her right reduces the estate; the other, that a right lost on remarriage does not. The model shows both sides; the dilemma is not resolved here. -/
namespace Talmud.OrphansSaleAndTheWidowsSustenance
open Catalog

def paragraph3 : List String := ["תא", "שמע", "דאמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "יתומין", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]
def paragraph4 : List String := ["יתיב", "רבי", "ירמיה", "קמיה", "דרבי", "אבהו", "וקא", "בעי", "מיניה", "אלמנתו", "מהו", "שתמעט", "בנכסים", "מי", "אמרינן", "כיון", "דאית", "לה", "מזוני", "ממעטא", "או", "דלמא", "כיון", "דאילו", "מנסבא", "לית", "לה", "השתא", "נמי", "לית", "לה"]

def words : List String := paragraph3 ++ paragraph4
abbrev saleStands (smallEstate soldFirst : Bool) : Bool := !smallEstate || soldFirst
abbrev widowReduces (hasSustenance losesOnRemarriage : Bool) : Bool := hasSustenance && !losesOnRemarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 3 = ["דאמר", "רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 3 = ["יתיב", "רבי", "ירמיה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 8 = ["יתומין", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]) ∧
    (saleStands true true = true ∧ saleStands false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 31).take 5 = ["כיון", "דאית", "לה", "מזוני", "ממעטא"]) ∧
    (widowReduces true false = true ∧ widowReduces true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OrphansSaleAndTheWidowsSustenance
