import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:6. The flag marks mules harnessed to the wagon, which is how Rabbi Abbahu tells Rav Taḥlifa bar Ma’arava to explain his teaching. They concern different cases, so they give different results exactly when attachment differs. -/
namespace Talmud.WagonAndMules
open Catalog

def words : List String := ["גמ׳", "תני", "רב", "תחליפא", "בר", "מערבא", "קמיה", "דרבי", "אבהו", "מכר", "את", "הקרון", "מכר", "את", "הפרדות", "והא", "אנן", "לא", "מכר", "תנן", "אמר", "ליה", "איסמייה", "אמר", "ליה", "לא", "תיתרגם", "מתניתיך", "באדוקין", "בו:"]

abbrev mulesSold (attached : Bool) := attached

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 3).take 3 = ["תחליפא", "בר", "מערבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 6 = ["מכר", "את", "הקרון", "מכר", "את", "הפרדות"]) ∧
    (mulesSold a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 25).take 5 = ["לא", "תיתרגם", "מתניתיך", "באדוקין", "בו:"]) ∧
    (mulesSold a ≠ mulesSold b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WagonAndMules
