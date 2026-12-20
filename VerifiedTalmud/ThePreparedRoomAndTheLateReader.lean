import VerifiedTalmud.Catalog
/-! 10b:20, 10b:32. The Shunammite offers four furnishings. The saying attributed to Abaye or Rabbi Yitzḥak gives Elisha as an example of accepting and Samuel of self-provision. Compare the offered set with declining it, without requiring either practice. After Rav Yehuda reports Shmuel’s deadline, two versions from Rav Ḥisda in Mar Ukva’s name differ about retaining the opening blessing. Only retaining it leaves the baraita’s two before and one after. -/
namespace Talmud.ThePreparedRoomAndTheLateReader
open Catalog

def paragraph20 : List String := ["ונשים", "לו", "שם", "מטה", "ושולחן", "וכסא", "ומנורה"]
def paragraph32 : List String := ["הקורא", "מכאן", "ואילך", "לא", "הפסיד:"]
def context10bp4 : List String := ["ר'", "לוי", "אמר", "על", "עסקי", "הקיר", "אמר", "לפניו", "רבונו", "של", "עולם", "ומה", "שונמית", "שלא", "עשתה", "אלא", "קיר", "אחת", "קטנה", "החיית", "את", "בנה", "אבי", "אבא", "שחפה", "את", "ההיכל", "כולו", "בכסף", "ובזהב", "על", "אחת", "כמה", "וכמה", "(ישעיהו", "לח,", "ג)", "זכר", "נא", "את", "אשר", "התהלכתי", "לפניך", "באמת", "ובלב", "שלם", "והטוב", "בעיניך", "עשיתי"]
def context10bp21 : List String := ["אמר", "אביי", "ואיתימא", "ר'", "יצחק", "הרוצה", "להנות", "יהנה", "כאלישע", "ושאינו", "רוצה", "להנות", "אל", "יהנה", "כשמואל", "הרמתי", "שנאמר", "(שמואל", "א", "ז,", "יז)", "ותשובתו", "הרמתה", "כי", "שם", "ביתו", "וא\"ר", "יוחנן", "שכל", "מקום", "שהלך", "שם", "ביתו", "עמו."]
def context10bp31 : List String := ["ר'", "יהושע", "אומר", "עד", "ג'", "שעות:", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יהושע:"]
def context10bp33 : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "ובלבד", "שלא", "יאמר", "יוצר", "אור"]
def context10bp34 : List String := ["מיתיבי", "הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "שהוא", "קורא", "בתורה", "אבל", "מברך", "הוא", "שתים", "לפניה", "ואחת", "לאחריה", "תיובתא", "דרב", "חסדא", "תיובתא"]
def context10bp35 : List String := ["איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "מאי", "לא", "הפסיד", "שלא", "הפסיד", "ברכות", "תניא", "נמי", "הכי", "הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "שקורא", "בתורה", "אבל", "מברך", "הוא", "שתים", "לפניה", "ואחת", "לאחריה"]
def words : List String := paragraph20 ++ paragraph32

def furnishings := ["מטה","שולחן","כסא","מנורה"]
def accepts (chooseHospitality : Bool) := if chooseHospitality then furnishings else []
def blessings (keepsOpening : Bool) : Nat := (if keepsOpening then 2 else 1) + 1

def inPassage (p : Person) : Bool :=
  if p = «shunamites» then decide ((context10bp4.drop 12).take 1 = ["שונמית"]) else
  if p = «elisha» then decide ((context10bp21.drop 8).take 1 = ["כאלישע"]) else
  if p = «samuel-(prophet)» then decide ((context10bp21.drop 14).take 2 = ["כשמואל", "הרמתי"]) else
  if p = «abaye» then decide ((context10bp21.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yitzhak» then decide ((context10bp21.drop 4).take 1 = ["יצחק"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context10bp31.drop 6).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context10bp31.drop 9).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-chisda» then decide ((context10bp33.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((context10bp33.drop 4).take 2 = ["מר", "עוקבא"]) else
  false

theorem four (choice : Bool) :
    (inPassage «shunamites» = true ∧
     inPassage «elisha» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 7 = ["ונשים", "לו", "שם", "מטה", "ושולחן", "וכסא", "ומנורה"]) ∧
    ((accepts choice).length = 4 ↔ choice = true) := by
  refine ⟨by decide, ?_⟩
  cases choice <;> decide

theorem keepBlessings (keep : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (context10bp34.drop 10).take 7 = ["אבל", "מברך", "הוא", "שתים", "לפניה", "ואחת", "לאחריה"] ∧
     (context10bp35.drop 11).take 3 = ["שלא", "הפסיד", "ברכות"] ∧
     (words.drop 7).take 5 = ["הקורא", "מכאן", "ואילך", "לא", "הפסיד:"]) ∧
    (blessings keep = 3 ↔ keep = true) := by
  refine ⟨by decide, ?_⟩
  cases keep <;> decide

end Talmud.ThePreparedRoomAndTheLateReader
