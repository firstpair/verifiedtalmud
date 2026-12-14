import VerifiedTalmud.Catalog
/-! 43a:4–5. That everything attached to the ground is not like land. The Gemara rejects this: then they should have disputed stripped vines, not laden ones. The first flag selects Rabbi Meir’s view, the second says the crop is ready to harvest. It concerns grapes ready for harvest: Rabbi Meir treats them as already harvested and so not like land; the Rabbis treat them as land. -/
namespace Talmud.AttachedGrapesLikeHarvested
open Catalog

def paragraph4 : List String := ["ר\"מ", "אומר", "יש", "דברים", "שהן", "כקרקע", "ואינן", "כקרקע", "כו':", "מכלל", "דרבי", "מאיר", "סבר", "כל", "המחובר", "לקרקע", "אינו", "כקרקע", "אדמיפלגי", "בטעונות", "ליפלגי", "בסרוקות"]
def paragraph5 : List String := ["(אלא)", "א\"ר", "יוסי", "ברבי", "חנינא", "הכא", "בענבים", "עומדות", "להבצר", "קמיפלגי", "דרבי", "מאיר", "סבר", "כבצורות", "דמיין", "ורבנן", "סברי", "לא", "כבצורות", "דמיין:"]

def words : List String := paragraph4 ++ paragraph5
abbrev likeLand (meirView readyToHarvest : Bool) : Bool := !(meirView && readyToHarvest)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 4 = ["מכלל", "דרבי", "מאיר", "סבר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 23).take 5 = ["א\"ר", "יוסי", "ברבי", "חנינא", "הכא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 9).take 9 = ["מכלל", "דרבי", "מאיר", "סבר", "כל", "המחובר", "לקרקע", "אינו", "כקרקע"]) ∧
    (likeLand true false = true ∧ likeLand false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 32).take 5 = ["דרבי", "מאיר", "סבר", "כבצורות", "דמיין"]) ∧
    (likeLand true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttachedGrapesLikeHarvested
