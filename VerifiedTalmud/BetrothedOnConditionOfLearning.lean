import VerifiedTalmud.Catalog
/-! 49b:1–2. The four flags mark study of halakhot, Sifra, Sifrei and Tosefta. He must have studied all four. The first flag marks that he can answer a question, the second that it is on the subject he studies, even the tractate of Kalla. He need not be like Shimon ben Azzai or Shimon ben Zoma; nor need a sage be like Rabbi Akiva and his colleagues. -/
namespace Talmud.BetrothedOnConditionOfLearning
open Catalog

def paragraph1 : List String := ["מאי", "תורה", "מדרש", "תורה", "והני", "מילי", "דאמר", "לה", "תנינא", "אבל", "אמר", "לה", "תנא", "אנא", "עד", "דתני", "הילכתא", "ספרא", "וסיפרי", "ותוספתא"]
def paragraph2 : List String := ["ע\"מ", "שאני", "תלמיד", "אין", "אומרים", "כשמעון", "בן", "עזאי", "וכשמעון", "בן", "זומא", "אלא", "כל", "ששואלין", "אותו", "בכ\"מ", "דבר", "אחד", "בלימודו", "ואומרו", "ואפילו", "במסכתא", "דכלה", "על", "מנת", "שאני", "חכם", "אין", "אומרים", "כחכמי", "יבנה", "כר'", "עקיבא", "וחביריו", "אלא", "כל", "ששואלים", "אותו", "דבר", "חכמה", "בכל", "מקום", "ואומרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev tannaCondition (halakhot sifra sifrei tosefta : Bool) := halakhot && sifra && sifrei && tosefta
abbrev studentCondition (answers onHisSubject : Bool) := answers && onHisSubject

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 25).take 3 = ["כשמעון", "בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 28).take 3 = ["וכשמעון", "בן", "זומא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 51).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase (h s f : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 6 = ["עד", "דתני", "הילכתא", "ספרא", "וסיפרי", "ותוספתא"]) ∧
    (tannaCondition true true true true = true ∧ tannaCondition h s f false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases f <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 3 = ["ואפילו", "במסכתא", "דכלה"]) ∧
    (studentCondition true true = true ∧ studentCondition false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BetrothedOnConditionOfLearning
