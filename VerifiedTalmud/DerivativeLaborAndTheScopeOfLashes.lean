import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:16, 3a:17–19, 3a:20–21, 3a:22. Leave the positions of Rabbi Yoḥanan and Rabbi Elazar unassigned. Take the work under discussion as outside the primary pair. The listed derivatives alone pass this narrower test. A broad prohibition can reach an unlisted task such as fertilizing. Compare it with the narrow test for liability, leaving the legal level of the additional restriction open. Use the aligned reading requiring work of a type performed both in an open field and in a vineyard. Characterize precisely when this is narrower than occurrence in either. In the alternative explanation following Rabbi Avin’s report from Rabbi Ilaa, no disagreement about that interpretive rule is necessary. A rabbinic prohibition supported by the verse need not add a case of lashes. -/
namespace Talmud.DerivativeLaborAndTheScopeOfLashes
open Catalog

def paragraph16 : List String := ["ומאן", "דאמר", "אינו", "לוקה", "אמר", "לך", "מכדי", "זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה", "למאי", "הלכתא", "כתבינהו", "רחמנא", "למימר", "דאהני", "תולדות", "הוא", "דמיחייב", "אתולדה", "אחרינא", "לא", "מיחייב"]
def paragraph17 : List String := ["ולא", "והתניא", "שדך", "לא", "תזרע", "וכרמך", "לא", "תזמור", "אין", "לי", "אלא", "זירוע", "וזימור", "מנין", "לעידור", "ולקישקוש", "ולכיסוח", "ת\"ל", "שדך", "לא", "כרמך", "לא", "לא", "כל", "מלאכה", "שבשדך", "ולא", "כל", "מלאכה", "שבכרמך"]
def paragraph18 : List String := ["ומנין", "שאין", "מקרסמין", "ואין", "מזרדין", "ואין", "מפסגין", "באילן", "ת\"ל", "שדך", "לא", "כרמך", "לא", "כל", "מלאכה", "שבשדך", "לא", "כל", "מלאכה", "שבכרמך", "לא"]
def paragraph19 : List String := ["מנין", "שאין", "מזבלין", "ואין", "מפרקין", "ואין", "מעשנין", "באילן", "ת\"ל", "שדך", "לא", "כרמך", "לא", "כל", "מלאכה", "שבשדך", "לא", "וכל", "מלאכה", "שבכרמך", "לא"]
def paragraph20 : List String := ["יכול", "לא", "יקשקש", "תחת", "הזיתים", "ולא", "יעדר", "תחת", "הגפנים", "ולא", "ימלא", "נקעים", "מים", "ולא", "יעשה", "עוגיות", "לגפנים", "תלמוד", "לומר", "שדך", "לא", "תזרע"]
def paragraph21 : List String := ["זריעה", "בכלל", "היתה", "ולמה", "יצתה", "להקיש", "אליה", "לומר", "לך", "מה", "זריעה", "מיוחדת", "עבודה", "שבשדה", "ושבכרם", "אף", "כל", "שהיא", "עבודה", "שבשדה", "ושבכרם"]
def paragraph22 : List String := ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]
def context3ap12 : List String := ["איתמר", "החורש", "בשביעית", "ר'", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "לוקה", "וחד", "אמר", "אינו", "לוקה", "לימא", "בדר'", "אבין", "אמר", "רבי", "אילעא", "קמיפלגי", "דאמר", "רבי", "אבין", "אמר", "ר'", "אילעא", "כל", "מקום", "שנאמר", "כלל", "בעשה", "ופרט", "בלא", "תעשה", "אין", "דנין", "אותו", "בכלל", "ופרט", "וכלל"]
def context3ap15 : List String := ["לא", "דכולי", "עלמא", "לית", "ליה", "דרבי", "אבין", "אמר", "ר'", "אילעא", "מאן", "דאמר", "לוקה", "שפיר"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

def narrow (baseWork listedDerivative : Bool) := baseWork || listedDerivative
def broad (field vineyard : Bool) := field && vineyard
def restricted (liable rabbinic : Bool) := liable || rabbinic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context3ap12.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context3ap12.drop 6).take 4 = ["אלעזר", "חד", "אמר", "לוקה"]) else
  if p = «rabbi-avin-(ravin)» then decide ((context3ap15.drop 5).take 2 = ["דרבי", "אבין"]) else
  if p = «rabbi-ilaa» then decide ((context3ap15.drop 9).take 4 = ["אילעא", "מאן", "דאמר", "לוקה"]) else
  false

theorem plowing (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (context3ap12.drop 1).take 2 = ["החורש", "בשביעית"] ∧
     (words.drop 18).take 8 = ["דאהני", "תולדות", "הוא", "דמיחייב", "אתולדה", "אחרינא", "לא", "מיחייב"]) ∧
    (narrow false d ≠ narrow true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem otherTasks (f v : Bool) :
    ((words.drop 39).take 4 = ["מנין", "לעידור", "ולקישקוש", "ולכיסוח"] ∧
     (words.drop 56).take 8 = ["ומנין", "שאין", "מקרסמין", "ואין", "מזרדין", "ואין", "מפסגין", "באילן"] ∧
     (words.drop 77).take 8 = ["מנין", "שאין", "מזבלין", "ואין", "מפרקין", "ואין", "מעשנין", "באילן"]) ∧
    (broad f v ≠ narrow false false ↔ f = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

theorem comparison (f v : Bool) :
    ((words.drop 98).take 5 = ["יכול", "לא", "יקשקש", "תחת", "הזיתים"] ∧
     (words.drop 129).take 6 = ["מה", "זריעה", "מיוחדת", "עבודה", "שבשדה", "ושבכרם"]) ∧
    (broad f v ≠ (f || v) ↔ f ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

theorem support (liable : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 141).take 4 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (restricted liable true ≠ liable ↔ liable = false) := by
  refine ⟨by decide, ?_⟩
  cases liable <;> decide

end Talmud.DerivativeLaborAndTheScopeOfLashes
