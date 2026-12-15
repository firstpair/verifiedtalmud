import VerifiedTalmud.Catalog
/-! 33a:13. The flag says the teacher explained even one thing. Rava says the teacher whose lost item comes first may be like Rav Seḥora, who explained to him only the word zohama listron. The flag says the scholar has died. Shmuel tore his garment for the scholar who had explained to him one point about bloodletting. -/
namespace Talmud.OneExplanationMakesAPrimaryTeacher
open Catalog

def words : List String := ["אמר", "רבא", "כגון", "רב", "סחורה", "דאסברן", "זוהמא", "ליסטרון", "שמואל", "קרע", "מאניה", "עליה", "ההוא", "מרבנן", "דאסבריה", "אחד", "יורד", "לאמת", "השחי", "ואחד", "פותח", "כיון"]

abbrev primaryTeacher (p : Person) (explainedOneThing : Bool) : Bool := decide (p = «rav-sechorah») && explainedOneThing
abbrev toreGarment (p : Person) (teacherDied : Bool) : Bool := decide (p = «shmuel-(amora)») && teacherDied

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-sechorah» then decide ((words.drop 3).take 2 = ["רב", "סחורה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sechorah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["כגון", "רב", "סחורה", "דאסברן", "זוהמא", "ליסטרון"]) ∧
    (primaryTeacher «rav-sechorah» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sechorah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["שמואל", "קרע", "מאניה", "עליה"]) ∧
    (toreGarment «shmuel-(amora)» b = b ∧ toreGarment «rava» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OneExplanationMakesAPrimaryTeacher
