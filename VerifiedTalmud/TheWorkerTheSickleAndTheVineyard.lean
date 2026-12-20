import VerifiedTalmud.Catalog
/-! 87b:9, 87b:12–13, 87b:16, 87b:20–21. If the altar connection of grapes and grain is also required, olives still qualify but general ground produce need not. Rav Pappa distinguishes an olive grove from an unqualified vineyard. Shmuel extends the class of produce by the sickle. The time limitation can come from placing goods in the owner’s vessel, leaving Rabbi Yitzḥak’s standing crop reading to cover produce beyond the sickle. Rava reserves a distinct function for the entry language. It identifies the hired worker, a condition independent of which harvest methods qualify the crop. Hold collection and appetite fixed. The first interpretation compares worker and owner on exemption, revisited on 88b. Independently, the worker eats only while gathering for the owner and before satiety. -/
namespace Talmud.TheWorkerTheSickleAndTheVineyard
open Catalog

def paragraph9 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "מזבח", "ואתא", "נמי", "זית", "דאית", "ביה", "צד", "מזבח"]
def paragraph12 : List String := ["והאי", "חרמש", "מיבעי", "ליה", "בשעת", "חרמש", "אכול", "שלא", "בשעת", "חרמש", "לא", "תיכול"]
def paragraph13 : List String := ["ההוא", "(דברים", "כג,", "כה)", "מואל", "כליך", "לא", "תתן", "נפקא", "תינח", "דבר", "חרמש", "דלאו", "בר", "חרמש", "מנא", "לן"]
def paragraph16 : List String := ["והשתא", "דנפקא", "לן", "מחרמש", "ומקמה", "כי", "תבא", "בכרם", "רעך", "למה", "לי"]
def paragraph20 : List String := ["כנפשך", "כנפש", "של", "בעל", "הבית", "כך", "נפשו", "של", "פועל", "מה", "נפשך", "אוכל", "ופטור", "אף", "נפשו", "של", "פועל", "אוכל", "ופטור"]
def paragraph21 : List String := ["שבעך", "ולא", "אכילה", "גסה", "ואל", "כליך", "לא", "תתן", "בשעה", "שאתה", "נותן", "לכליו", "של", "בעל", "הבית", "אתה", "אוכל", "ובשעה", "שאי", "אתה", "נותן", "לכליו", "של", "בעה\"ב", "אי", "אתה", "אוכל"]
def context87bp10 : List String := ["וזית", "במה", "הצד", "אתי", "הוא", "גופיה", "כרם", "איקרי", "דכתיב", "(שופטים", "טו,", "ה)", "ויבער", "מגדיש", "ועד", "קמה", "ועד", "כרם", "זית", "אמר", "רב", "פפא", "כרם", "זית", "אקרי", "כרם", "סתמא", "לא", "אקרי"]
def context87bp11 : List String := ["מכל", "מקום", "קשיא", "אלא", "אמר", "שמואל", "אמר", "קרא", "וחרמש", "לרבות", "כל", "בעלי", "חרמש"]
def context87bp14 : List String := ["אלא", "אמר", "ר'", "יצחק", "אמר", "קרא", "קמה", "לרבות", "כל", "בעלי", "קמה", "והא", "אמרת", "קמה", "קמה", "דמיחייבא", "בחלה"]
def context87bp17 : List String := ["אמר", "רבא", "להלכותיו", "כדתניא", "כי", "תבא", "נאמר", "כאן", "ביאה", "ונאמר", "להלן", "(דברים", "כד,", "טו)", "לא", "תבא", "עליו", "השמש", "מה", "להלן", "בפועל", "הכתוב", "מדבר", "אף", "כאן", "בפועל", "הכתוב", "מדבר"]
def context87bp8 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שכן", "דבר", "שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "אף", "כל", "דבר", "שגידולי", "קרקע", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]
def context87bp15 : List String := ["הני", "מילי", "מקמי", "דניתי", "חרמש", "השתא", "דאתי", "חרמש", "איתרבי", "ליה", "כל", "דבר", "חרמש", "ואף", "על", "גב", "דלא", "מיחייב", "בחלה", "קמה", "למה", "לי", "לרבות", "כל", "בעלי", "קמה"]
def context88bp2 : List String := ["אלא", "כנפשך", "למאי", "אתא", "לכדתניא", "כנפשך", "מה", "נפשך", "אם", "חסמת", "פטור", "אף", "פועל", "אם", "חסמת", "פטור"]
def words : List String := paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph20 ++ paragraph21

def shared (altar ground ripe : Bool) := altar && ground && ripe
def scope (sickle standing : Bool) := sickle || standing
def eats (hired collecting full : Bool) := hired && collecting && !full

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context87bp10.drop 19).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((context87bp11.drop 4).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yitzhak» then decide ((context87bp14.drop 3).take 2 = ["יצחק", "אמר"]) else
  if p = «rava» then decide ((context87bp17.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem olive (ground ripe : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context87bp8.drop 10).take 4 = ["שכן", "דבר", "שגידולי", "קרקע"] ∧
     (words.drop 4).take 12 = ["שכן", "יש", "בהן", "צד", "מזבח", "ואתא", "נמי", "זית", "דאית", "ביה", "צד", "מזבח"]) ∧
    (shared true ground ripe ≠ shared false ground ripe ↔ ground = true ∧ ripe = true) := by
  refine ⟨by decide, ?_⟩
  cases ground <;> cases ripe <;> decide

theorem harvest (sickle standing : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (context87bp15.drop 22).take 4 = ["לרבות", "כל", "בעלי", "קמה"] ∧
     (words.drop 20).take 8 = ["בשעת", "חרמש", "אכול", "שלא", "בשעת", "חרמש", "לא", "תיכול"] ∧
     (words.drop 40).take 5 = ["דלאו", "בר", "חרמש", "מנא", "לן"]) ∧
    (scope sickle standing ≠ sickle ↔ sickle = false ∧ standing = true) := by
  refine ⟨by decide, ?_⟩
  cases sickle <;> cases standing <;> decide

theorem vineyard (hired : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 10 = ["דנפקא", "לן", "מחרמש", "ומקמה", "כי", "תבא", "בכרם", "רעך", "למה", "לי"]) ∧
    (eats true true false = true ∧ eats false true false = false ∧ (eats hired true false = true ↔ hired = true)) := by
  refine ⟨by decide, ?_⟩
  cases hired <;> decide

theorem timeAndAppetite (gathering full : Bool) :
    ((context88bp2.drop 11).take 5 = ["אף", "פועל", "אם", "חסמת", "פטור"] ∧
     (words.drop 65).take 10 = ["מה", "נפשך", "אוכל", "ופטור", "אף", "נפשו", "של", "פועל", "אוכל", "ופטור"] ∧
     (words.drop 75).take 4 = ["שבעך", "ולא", "אכילה", "גסה"] ∧
     (words.drop 83).take 9 = ["בשעה", "שאתה", "נותן", "לכליו", "של", "בעל", "הבית", "אתה", "אוכל"]) ∧
    (eats true gathering full = true ↔ gathering = true ∧ full = false) := by
  refine ⟨by decide, ?_⟩
  cases gathering <;> cases full <;> decide

end Talmud.TheWorkerTheSickleAndTheVineyard
