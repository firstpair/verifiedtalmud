import VerifiedTalmud.Catalog
/-! 76b:17–18. A true flag means the date of the document is taken as evidence of its terms, the view attributed to Rabbi Yose. Rav Yehuda in the name of Shmuel identifies the court as the one that permitted oil. The model compares two courts by this single premise. -/
namespace Talmud.OilCourtDateProves
open Catalog

def paragraph17 : List String := ["גמ׳", "תנא", "רבותינו", "התירוה", "לינשא"]
def paragraph18 : List String := ["מאן", "רבותינו", "אמר", "רב", "יהודה", "אמר", "שמואל", "בי", "דינא", "דשרו", "מישחא", "סברי", "לה", "כרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayRemarry (dateProves : Bool) := dateProves

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 3 = ["רבותינו", "התירוה", "לינשא"]) ∧
    (mayRemarry d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 5 = ["זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (mayRemarry a ≠ mayRemarry b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OilCourtDateProves
