import VerifiedTalmud.Catalog
/-! 143b:5. “To my sons” with one son and a daughter; the flag says whether there is only one son. Do people call one son “my sons”? -/
namespace Talmud.ToMySons
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "נכסיי", "לבניי", "הוה", "ליה", "ברא", "וברתא", "מי", "קרו", "אינשי", "לברא", "בניי", "(ולסלוקי", "לברתא", "מעישור", "קאתי)", "או", "דלמא", "לא", "קרו", "אינשי", "לברא", "בניי", "ולמושכה", "לברתא", "במתנה", "קאתי"]

abbrev singular2660 (onlyOneSon : Bool) : Bool := onlyOneSon

theorem textualCase  :
    ((words.drop 0).take 9 = ["ההוא", "דאמר", "להו", "נכסיי", "לבניי", "הוה", "ליה", "ברא", "וברתא"]) ∧
    (singular2660 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["מי", "קרו", "אינשי", "לברא", "בניי"]) ∧
    (singular2660 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToMySons
