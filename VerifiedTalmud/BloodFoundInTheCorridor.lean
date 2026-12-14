import VerifiedTalmud.Catalog
/-! 17b:10–12. The first flag records that the blood is treated as certainly impure, as Rabbi Ḥiyya teaches; Rav Ketina treats it as doubtful. The second records that teruma was touched. The first flag selects the formulation that follows the concern, the second the view of Rav Ketina. The other formulation supports Rabbi Ḥiyya. -/
namespace Talmud.BloodFoundInTheCorridor
open Catalog

def paragraph10 : List String := ["תני", "רבי", "חייא", "דם", "הנמצא", "בפרוזדור", "חייבין", "עליו", "על", "ביאת", "מקדש", "ושורפין", "עליו", "את", "התרומה", "ורב", "קטינא", "אמר", "אין", "חייבין", "עליו", "על", "ביאת", "מקדש", "ואין", "שורפין", "עליו", "את", "התרומה"]
def paragraph11 : List String := ["להך", "לישנא", "דאמר", "אביי", "אי", "בתר", "חששא", "אזלת", "מסייע", "ליה", "לרב", "קטינא", "ופליגא", "דרבי", "חייא"]
def paragraph12 : List String := ["להך", "לישנא", "דאמרת", "אי", "בתר", "חזקה", "אזלת", "מסייע", "ליה", "לרבי", "חייא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev burnsTeruma (certain touched : Bool) := certain && touched
abbrev supports (followsConcern ketinaView : Bool) := followsConcern == ketinaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["תני", "רבי", "חייא"]) else
  if p = «rav-ketina» then decide ((words.drop 15).take 3 = ["ורב", "קטינא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 31).take 2 = ["דאמר", "אביי"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 9 = ["חייבין", "עליו", "על", "ביאת", "מקדש", "ושורפין", "עליו", "את", "התרומה"]) ∧
    (burnsTeruma c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (f k : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 11 = ["אי", "בתר", "חששא", "אזלת", "מסייע", "ליה", "לרב", "קטינא", "ופליגא", "דרבי", "חייא"]) ∧
    (supports f k = true ↔ f = k) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases k <;> decide

end Talmud.BloodFoundInTheCorridor
