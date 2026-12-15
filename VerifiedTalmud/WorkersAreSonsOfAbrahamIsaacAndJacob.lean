import VerifiedTalmud.Catalog
/-! 86b:1. He went and promised them food without limit, so his obligation could not be discharged unless a limit was stated. The first flag is that food was promised; the second that a limit was stated. The father, Rabbi Yoḥanan ben Matya, has no catalog entry. The workers are descendants of Abraham, Isaac and Jacob, so an open promise of food is boundless; without a promise there is nothing to discharge. -/
namespace Talmud.WorkersAreSonsOfAbrahamIsaacAndJacob
open Catalog

def words : List String := ["ריבה", "להן", "ומעשה", "נמי", "בר'", "יוחנן", "בן", "מתיא", "שאמר", "לבנו", "צא", "שכור", "לנו", "פועלים", "הלך", "ופסק", "להן", "מזונות", "וכשבא", "אצל", "אביו", "אמר", "לו", "בני", "אפילו", "אתה", "עושה", "להן", "כסעודת", "שלמה", "בשעתו", "לא", "יצאת", "ידי", "חובתך", "עמהן", "שהן", "בני", "אברהם", "יצחק", "ויעקב"]

abbrev discharged (promisedFood limitStated : Bool) : Bool := !promisedFood || limitStated

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 38).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 39).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 40).take 1 = ["ויעקב"]) else
  if p = «king-solomon» then decide ((words.drop 29).take 1 = ["שלמה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 14).take 4 = ["הלך", "ופסק", "להן", "מזונות"]) ∧
    (discharged true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 36).take 5 = ["שהן", "בני", "אברהם", "יצחק", "ויעקב"]) ∧
    (discharged false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WorkersAreSonsOfAbrahamIsaacAndJacob
