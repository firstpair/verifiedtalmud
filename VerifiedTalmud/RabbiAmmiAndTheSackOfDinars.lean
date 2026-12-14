import VerifiedTalmud.Catalog
/-! 134b:11–12. The first flag marks that he acquired the coins on behalf of the poor, the second that the taker is a distinguished person. The first answer is that Rabbi Ammi took them for the poor. Alternatively, a distinguished person such as Rabbi Ammi, head of the academy, is different and may take for himself, as the High Priest is made great by his brethren. -/
namespace Talmud.RabbiAmmiAndTheSackOfDinars
open Catalog

def paragraph11 : List String := ["ההוא", "שקא", "דדינרי", "דאתא", "לבי", "מדרשא", "קדים", "רבי", "אמי", "וזכה", "בהן", "והיכי", "עביד", "הכי", "והא", "כתיב", "ונתן", "ולא", "שיטול", "מעצמו", "רבי", "אמי", "נמי", "לעניים", "זכה", "בהן"]
def paragraph12 : List String := ["ואיבעית", "אימא", "אדם", "חשוב", "שאני", "דתניא", "(ויקרא", "כא,", "י)", "והכהן", "הגדול", "מאחיו", "שיהא", "גדול", "מאחיו", "בנוי", "בחכמה", "ובעושר"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayAcquire (forThePoor distinguished : Bool) := forThePoor || distinguished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 6).take 3 = ["קדים", "רבי", "אמי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 6).take 5 = ["קדים", "רבי", "אמי", "וזכה", "בהן"]) ∧
    (mayAcquire true d = true ∧ mayAcquire false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 28).take 3 = ["אדם", "חשוב", "שאני"]) ∧
    (mayAcquire p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RabbiAmmiAndTheSackOfDinars
