import VerifiedTalmud.Catalog
/-! 43a:12–13. The first flag says the building is fit for dwelling, the second that he has dedicated it. A storehouse or barn counts as a house; a gatehouse, portico or balcony does not. The first flag says the builder is a robber, the second selects Rabbi Yosei HaGelili’s view. For him “fainthearted” means one who fears his transgressions, so a robber goes home anyway. Rabbi Eliezer ben Yaakov, who excludes the robber, is left unnamed because the catalog has two entries of that name. -/
namespace Talmud.HouseFitForDwelling
open Catalog

def paragraph12 : List String := ["בית", "אין", "לי", "אלא", "בית", "מנין", "לרבות", "בית", "התבן", "ובית", "הבקר", "ובית", "העצים", "ובית", "האוצרות", "ת\"ל", "אשר", "בנה", "מכל", "מקום", "יכול", "שאני", "מרבה", "אף", "הבונה", "בית", "שער", "אכסדרה", "ומרפסת", "תלמוד", "לומר", "בית", "מה", "בית", "הראוי", "לדירה", "אף", "כל", "הראוי", "לדירה"]
def paragraph13 : List String := ["ר'", "אליעזר", "בן", "יעקב", "אומר", "בית", "כמשמעו", "לא", "חנך", "ולא", "חנכו", "פרט", "לגזלן", "לימא", "דלא", "כרבי", "יוסי", "הגלילי", "דאי", "רבי", "יוסי", "הגלילי", "הא", "אמר", "ורך", "הלבב", "זה", "המתיירא"]

def words : List String := paragraph12 ++ paragraph13
abbrev returnsHome (fitForDwelling dedicated : Bool) := fitForDwelling && !dedicated
abbrev sentBack (robber yoseHagliliView : Bool) := !robber || yoseHagliliView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 58).take 4 = ["דאי", "רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 32).take 8 = ["מה", "בית", "הראוי", "לדירה", "אף", "כל", "הראוי", "לדירה"]) ∧
    (returnsHome f d = true ↔ f = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 51).take 7 = ["פרט", "לגזלן", "לימא", "דלא", "כרבי", "יוסי", "הגלילי"]) ∧
    (sentBack true y = y ∧ sentBack false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HouseFitForDwelling
