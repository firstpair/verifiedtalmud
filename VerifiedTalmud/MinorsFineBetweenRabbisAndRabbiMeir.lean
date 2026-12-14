import VerifiedTalmud.Catalog
/-! 36a:3. The first flag says the girl is a minor, the second that the ruling follows the Rabbis. The Rabbis give a minor the fine; an adult girl receives it on either view. Rabbi Meir (ר"מ) denies a minor the fine, so the Gemara splits the baraita: first clause the Rabbis, last clause Rabbi Meir. -/
namespace Talmud.MinorsFineBetweenRabbisAndRabbiMeir
open Catalog

def words : List String := ["הממאנת", "אין", "לה", "לא", "קנס", "ולא", "פיתוי", "הא", "קטנה", "בעלמא", "אית", "לה", "מני", "רבנן", "היא", "דאמרי", "קטנה", "יש", "לה", "קנס", "אימא", "סיפא", "איילונית", "אין", "לה", "לא", "קנס", "ולא", "פיתוי", "אתא", "לר\"מ", "דאמר", "קטנה", "אין", "לה", "קנס", "והא", "מקטנותה", "יצתה", "לבגר", "רישא", "רבנן", "וסיפא", "ר\"מ"]

abbrev fine (minor rabbisView : Bool) : Bool := !minor || rabbisView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 42).take 2 = ["וסיפא", "ר\"מ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 8 = ["מני", "רבנן", "היא", "דאמרי", "קטנה", "יש", "לה", "קנס"]) ∧
    (fine true true = true ∧ fine false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["דאמר", "קטנה", "אין", "לה", "קנס"]) ∧
    (fine true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MinorsFineBetweenRabbisAndRabbiMeir
