import VerifiedTalmud.Catalog
/-! 84b:14, 84b:18. In the challenge to the reading of Rav’s rule reported by Rav Yehuda, distinguish assembly membership from priestly standing. An eligible Israelite woman and a brother qualified for priestly service can satisfy separate descriptions. In the proposed narrow reading of the general parity teaching, only universal prohibitions would follow without another text. Apply Rava’s condition that the man himself is warned. -/
namespace Talmud.DifferentStandardsForTheTwoSpouses
open Catalog

def paragraph14 : List String := ["אי", "הכי", "יש", "לו", "אח", "כשר", "נמי", "כשר", "לקהל", "מכלל", "דהוא", "פסול", "לקהל", "אלא", "לאו", "כהן", "ומדהוא", "כהן", "היא", "כהנת", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph18 : List String := ["אי", "מההיא", "הוה", "אמינא", "לאו", "השוה", "בכל", "אבל", "לאו", "שאינו", "שוה", "בכל", "לא"]
def context84bp12 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "לא", "הוזהרו", "כשרות", "להנשא", "לפסולין", "לימא", "מסייע", "ליה", "חלל", "שנשא", "כשרה", "מאי", "לאו", "כהנת", "[הראויה", "לו]", "ומאי", "כשרה", "כשרה", "לכהונה"]
def context84bp17 : List String := ["והא", "מהכא", "נפקא", "מדרב", "יהודה", "אמר", "רב", "נפקא", "דאמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאות", "האדם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]
def context84bp16 : List String := ["אמר", "רבא", "כל", "היכא", "דהוא", "מוזהר", "היא", "מוזהרת", "וכל", "היכא", "דהוא", "לא", "מוזהר", "היא", "לא", "מזדהרא"]
def context84bp13 : List String := ["לא", "ישראלית", "ומאי", "כשרה", "כשרה", "לקהל"]
def words : List String := paragraph14 ++ paragraph18

def included (universal extensionFound : Bool) := universal || extensionFound

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context84bp12.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context84bp12.drop 4).take 4 = ["אמר", "רב", "לא", "הוזהרו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context84bp17.drop 15).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  if p = «rava» then decide ((context84bp16.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem fitnessForWhat (assembly brotherFit priestWoman : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context84bp13.drop 4).take 2 = ["כשרה", "לקהל"] ∧
     (words.drop 20).take 6 = ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    ((assembly && brotherFit) ≠ (assembly && priestWoman && brotherFit) ↔ assembly = true ∧ brotherFit = true ∧ priestWoman = false) := by
  refine ⟨by decide, ?_⟩
  cases assembly <;> cases brotherFit <;> cases priestWoman <;> decide

theorem extraWarning (he u : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 9 = ["לאו", "השוה", "בכל", "אבל", "לאו", "שאינו", "שוה", "בכל", "לא"]) ∧
    ((he && included u true) ≠ (he && included u false) ↔ he = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases he <;> cases u <;> decide

end Talmud.DifferentStandardsForTheTwoSpouses
