import VerifiedTalmud.Catalog
/-! 30b:11–12. The flags mark that the act is forbidden only as a rabbinic shevut and that it is twilight. Symmachus holds with the Rabbis that such acts were decreed against at twilight. The flags mark that the food is fit for this person and that it is two meals’ worth. Rabbi Zeira: the mishna follows Symmachus, who requires what is fit for him. -/
namespace Talmud.SymmachusAndTheTwilightDecree
open Catalog

def paragraph11 : List String := ["ומאי", "פסקא", "אלא", "סומכוס", "סבר", "לה", "כרבנן", "דאמרי", "כל", "דבר", "שהוא", "משום", "שבות", "גזרו", "עליו", "בין", "השמשות"]
def paragraph12 : List String := ["כמאן", "אזלא", "הא", "דתנן", "יש", "שאמרו", "הכל", "לפי", "מה", "שהוא", "אדם", "מלא", "קומצו", "מנחה", "ומלא", "חפניו", "קטרת", "והשותה", "מלא", "לוגמיו", "ביום", "הכפורים", "ובמזון", "שתי", "סעודות", "לעירוב", "כמאן", "א\"ר", "זירא", "סומכוס", "היא", "דאמר", "מאי", "דחזי", "ליה", "בעינן"]

def words : List String := paragraph11 ++ paragraph12
abbrev forbiddenAtTwilight (shevut twilight : Bool) : Bool := shevut && twilight
abbrev measureFits (fitForHim twoMeals : Bool) : Bool := fitForHim && twoMeals

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 3).take 1 = ["סומכוס"]) else
  if p = «rav-zera» then decide ((words.drop 45).take 1 = ["זירא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 9 = ["כל", "דבר", "שהוא", "משום", "שבות", "גזרו", "עליו", "בין", "השמשות"]) ∧
    (forbiddenAtTwilight s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (f m : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 46).take 7 = ["סומכוס", "היא", "דאמר", "מאי", "דחזי", "ליה", "בעינן"]) ∧
    (measureFits f m = true → f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.SymmachusAndTheTwilightDecree
