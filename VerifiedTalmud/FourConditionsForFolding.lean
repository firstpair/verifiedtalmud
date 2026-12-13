import VerifiedTalmud.Catalog
/-! 113a:12. The school of Rabbi Yannai restricts folding to one person, new white garments and no change of clothing. Each condition remains necessary after the later qualifications. A change of clothing reverses the answer exactly when all three earlier conditions already hold. -/
namespace Talmud.FourConditionsForFolding
open Catalog

def words : List String := ["גמ׳", "אמרי", "דבי", "רבי", "ינאי", "לא", "שנו", "אלא", "באדם", "אחד", "אבל", "בשני", "בני", "אדם", "לא", "ובאדם", "אחד", "נמי", "לא", "אמרן", "אלא", "בחדשים", "אבל", "בישנים", "לא", "וחדשים", "נמי", "לא", "אמרן", "אלא", "בלבנים", "אבל", "בצבועים", "לא", "ולא", "אמרן", "אלא", "שאין", "לו", "להחליף", "אבל", "יש", "לו", "להחליף", "לא"]

def mayFold (alone fresh white spare : Bool) := alone && fresh && white && !spare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 3).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (a f w s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 8).take 7 = ["באדם", "אחד", "אבל", "בשני", "בני", "אדם", "לא"] ∧
     (words.drop 21).take 4 = ["בחדשים", "אבל", "בישנים", "לא"] ∧
     (words.drop 30).take 4 = ["בלבנים", "אבל", "בצבועים", "לא"] ∧
     (words.drop 37).take 8 = ["שאין", "לו", "להחליף", "אבל", "יש", "לו", "להחליף", "לא"]) ∧
    (mayFold a f w s = true ↔ a = true ∧ f = true ∧ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> cases w <;> cases s <;> decide

theorem consequence (a f w : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 34).take 11 = ["ולא", "אמרן", "אלא", "שאין", "לו", "להחליף", "אבל", "יש", "לו", "להחליף", "לא"]) ∧
    (mayFold a f w false ≠ mayFold a f w true ↔ a = true ∧ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> cases w <;> decide

end Talmud.FourConditionsForFolding
