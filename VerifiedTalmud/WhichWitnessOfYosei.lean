import VerifiedTalmud.Catalog
/-! 82b:12. Read the short attribution with its continuation. Rav favors the independent baraita of Rabbi Yosei over the mishnah for this disagreement. The preference is modeled only for these two witnesses. The response takes the departure from a joint attribution as evidence of revision. The proposed priority depends on granting that inference. It is not a rule resolving every contradiction. -/
namespace Talmud.WhichWitnessOfYosei
open Catalog

def words : List String := ["אמר", "רב"]

def context82bp12 : List String := ["אמר", "רב"]
def context83ap1 : List String := ["ליתא", "למתניתין", "מקמי", "ברייתא", "דתניא", "רבי", "יוסי", "אומר", "אנדרוגינוס", "בריה", "בפני", "עצמה", "הוא", "ולא", "הכריעו", "בו", "חכמים", "אם", "זכר", "אם", "נקבה"]
def context83ap2 : List String := ["אדרבה", "ליתא", "לברייתא", "מקמי", "מתניתין", "מדשבקיה", "רבי", "יוסי", "לבר", "זוגיה", "ש\"מ", "הדר", "ביה"]
def preferTeaching (independentLater : Bool) := if independentLater then "baraita" else "mishnah"
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context82bp12.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context83ap1.drop 5).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (((context83ap1.drop 0).take 4 = ["ליתא", "למתניתין", "מקמי", "ברייתא"]) ∧ (preferTeaching true = "baraita")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (later : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (((context83ap2.drop 10).take 3 = ["ש\"מ", "הדר", "ביה"]) ∧ (preferTeaching later = "baraita" ↔ later = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.WhichWitnessOfYosei
