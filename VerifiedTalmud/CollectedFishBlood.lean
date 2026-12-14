import VerifiedTalmud.Catalog
/-! 21b:15–16. A true flag means the blood was collected in a vessel, the case of Rav’s ruling. Blood on the loaf has separated from the body and is scraped off; blood between the teeth has not and may be swallowed. -/
namespace Talmud.CollectedFishBlood
open Catalog

def paragraph15 : List String := ["אמר", "רב", "דם", "דגים", "שכינסו", "אסור", "מיתיבי", "דם", "דגים", "דם", "חגבים", "מותר", "ואפילו", "לכתחלה", "ההיא", "בשלא", "כינסו", "כי", "קא", "אמר", "רב", "בשכינסו"]
def paragraph16 : List String := ["דכוותה", "גבי", "מהלכי", "שתים", "בשלא", "כינסו", "מי", "אסור", "והא", "תניא", "דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו", "של", "בין", "השינים", "מוצצו", "ובולעו", "ואינו", "חושש"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitted (collected : Bool) := !collected
abbrev humanBloodPermitted (separated : Bool) := !separated

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "דם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["דם", "דגים", "שכינסו", "אסור"] ∧
     (words.drop 14).take 3 = ["ההיא", "בשלא", "כינסו"]) ∧
    (permitted c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 32).take 11 = ["דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו", "של", "בין", "השינים", "מוצצו", "ובולעו"]) ∧
    (humanBloodPermitted true = false ∧ humanBloodPermitted false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectedFishBlood
