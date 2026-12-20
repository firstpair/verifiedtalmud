import VerifiedTalmud.Catalog
/-! 25b:1, 25b:7, 25b:8. In the proposed distinction the sin-offering case is independent of location. Excluding the location alone as a reason for death of other offspring leaves exactly that first category. In the discussion of Rabbi Akiva take Rav Huna’s report of Rav as the positive case. The deduction makes a prior assignment to pasture necessary even with the stated slaughter intention. Compare restriction to the named instance with the extension to comparable pairs. The continuation supplies undivided funds after death. -/
namespace Talmud.FromPastureToAnOffering
open Catalog

def paragraph1 : List String := ["וולדי", "קדשים", "בבית", "הבחירה", "קמ\"ל", "דלא"]
def paragraph7 : List String := ["טעמא", "דניתק", "הא", "לא", "ניתק", "לא", "דאמר", "קרא", "הוא", "בהוייתו", "יהא"]
def paragraph8 : List String := ["אמר", "מר", "הלכה", "היא", "בנזיר", "ותו", "ליכא", "והתניא", "ושאר", "חייבי", "קינין", "שבתורה"]
def context25ap7 : List String := ["קתני", "יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "בשביל", "שימותו", "ת\"ל", "ועשית", "עולותיך", "אמאי", "הא", "ולד", "חטאת", "הוא", "דגמירין", "בה", "מיתה", "אי", "לאו", "קרא", "ה\"א", "ולד", "חטאת", "בכל", "מקום"]
def context25bp6 : List String := ["הכי", "נמי", "וכי", "אתא", "קרא", "לדרב", "דאמר", "רב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "לשם", "עולה", "כשר"]
def context25bp5 : List String := ["ר\"ע", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "אשם", "הוא", "בהוייתו", "יהא:", "למה", "לי", "קרא", "גמרא", "גמירין", "לה", "כל", "שבחטאת", "מתה", "באשם", "רועה"]
def context26ap1 : List String := ["שהפרישו", "מעות", "לקיניהם", "רצה", "להביא", "בהן", "חטאת", "בהמה", "יביא", "עולת", "בהמה", "יביא", "מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה"]
def words : List String := paragraph1 ++ paragraph7 ++ paragraph8

def validBurnt (pasture slaughteredAsBurnt : Bool) := pasture && slaughteredAsBurnt
def commonObligation (nazir birds : Bool) := nazir || birds

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context25bp6.drop 6).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rav» then decide ((context25bp6.drop 9).take 5 = ["אמר", "רב", "אשם", "שניתק", "לרעייה"]) else
  if p = «rabbi-akiva» then decide ((context25bp5.drop 0).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem location (isSin temple : Bool) :
    ((context25ap7.drop 26).take 4 = ["ולד", "חטאת", "בכל", "מקום"] ∧
     (words.drop 0).take 6 = ["וולדי", "קדשים", "בבית", "הבחירה", "קמ\"ל", "דלא"]) ∧
    ((isSin || (temple && false)) = isSin) := by
  refine ⟨by decide, ?_⟩
  cases isSin <;> cases temple <;> decide

theorem designation (p i : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["טעמא", "דניתק", "הא", "לא", "ניתק", "לא"]) ∧
    (validBurnt false i = false ∧ validBurnt p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem birds (n b : Bool) :
    ((context26ap1.drop 12).take 7 = ["מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה"] ∧
     (words.drop 19).take 5 = ["הלכה", "היא", "בנזיר", "ותו", "ליכא"] ∧
     (words.drop 25).take 4 = ["ושאר", "חייבי", "קינין", "שבתורה"]) ∧
    (commonObligation n b ≠ n ↔ b = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.FromPastureToAnOffering
