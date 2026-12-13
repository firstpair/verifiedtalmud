import VerifiedTalmud.Catalog
/-! 6a:6–7. On the proposed account, both the uncertain case and the disputed transmission rule are necessary. The views differ in this concern only when the case is possible. If an independent ground could produce the same concern, the concern alone would no longer distinguish the views. The proposed attribution requires that ground to be absent and the case possible. -/
namespace Talmud.HisdaAndTheProposedAttribution
open Catalog

def paragraph6 : List String := ["אטו", "ברשיעי", "עסקינן", "אלא", "שמא", "יבא", "על", "אשתו", "ותמצא", "ספק", "נדה"]
def paragraph7 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "חסדא", "כמאן", "כרבי", "עקיבא", "דאמר", "נדה", "מטמאה", "את", "בועלה", "דאי", "רבנן", "הא", "אמרי", "אין", "נדה", "מטמאה", "את", "בועלה"]

def words : List String := paragraph6 ++ paragraph7
def concern (possible transmits : Bool) := possible && transmits

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 14).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 3 = ["ותמצא", "ספק", "נדה"] ∧
     (words.drop 17).take 7 = ["כרבי", "עקיבא", "דאמר", "נדה", "מטמאה", "את", "בועלה"] ∧
     (words.drop 28).take 5 = ["אין", "נדה", "מטמאה", "את", "בועלה"]) ∧
    (concern p true ≠ concern p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p g : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 5 = ["אמרוה", "רבנן", "קמיה", "דרב", "חסדא"] ∧
     (words.drop 24).take 9 = ["דאי", "רבנן", "הא", "אמרי", "אין", "נדה", "מטמאה", "את", "בועלה"]) ∧
    ((concern p true || g) ≠ (concern p false || g) ↔ p = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.HisdaAndTheProposedAttribution
