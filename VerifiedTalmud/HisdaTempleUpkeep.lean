import VerifiedTalmud.Catalog
/-! 41b:20. Rav Ḥisda identifies Rabbi Yehuda. The baraita he cites permits an animal with the stated blemish to be dedicated for Temple repairs. In the two cases contrasted, an unblemished animal fit for the altar is excluded. The continuation is 42a:1. -/
namespace Talmud.HisdaTempleUpkeep
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "הא", "מני"]

def context42ap1 : List String := ["רבי", "יהודה", "היא", "דתניא", "(ויקרא", "כב,", "כג)", "שור", "ושה", "שרוע", "וקלוט", "נדבה", "תעשה", "אותו", "אותו", "אתה", "מתפיס", "לבדק", "הבית", "ואי", "אתה", "מתפיס", "תמימים", "לבדק", "הבית", "מכאן", "אמרו", "כל", "המתפיס", "תמימים", "לבדק", "הבית", "עובר", "בעשה"]
def permittedForRepairs (blemished : Bool) : Bool := blemished

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "חסדא", "הא", "מני"]) ∧
    ((context42ap1.drop 14).take 11 = ["אותו", "אתה", "מתפיס", "לבדק", "הבית", "ואי", "אתה", "מתפיס", "תמימים", "לבדק", "הבית"] ∧ (permittedForRepairs true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (blemished : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "חסדא", "הא", "מני"]) ∧
    ((context42ap1.drop 14).take 11 = ["אותו", "אתה", "מתפיס", "לבדק", "הבית", "ואי", "אתה", "מתפיס", "תמימים", "לבדק", "הבית"] ∧ (permittedForRepairs blemished = false ↔ blemished = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases blemished <;> decide

end Talmud.HisdaTempleUpkeep
