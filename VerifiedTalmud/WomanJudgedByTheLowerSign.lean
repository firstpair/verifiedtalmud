import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 48b:2–4. Scripture equates woman and man; a man is judged by the lower sign alone, so the first flag decides. Rabbi Eliezer son of Rabbi Tzadok reports the Yavne reading. The baraita disregards the upper sign; the result is the same with or without it. -/
namespace Talmud.WomanJudgedByTheLowerSign
open Catalog

def paragraph2 : List String := ["דכולי", "עלמא", "מיהא", "אתחתון", "סמכינן", "מנלן", "אמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "אמר", "קרא", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאות", "האדם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה", "מה", "איש", "בסימן", "אחד", "אף", "אשה", "בסימן", "אחד"]
def paragraph3 : List String := ["ואימא", "או", "האי", "או", "האי", "כאיש", "מה", "איש", "תחתון", "ולא", "עליון", "אף", "אשה", "תחתון", "ולא", "עליון"]
def paragraph4 : List String := ["תניא", "נמי", "הכי", "א\"ר", "אליעזר", "בר'", "צדוק", "כך", "היו", "מפרשין", "ביבנה", "ואמרו", "כיון", "שבא", "תחתון", "שוב", "אין", "משגיחין", "על", "עליון"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev adultWoman (lower upper : Bool) := lower

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "וכן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph2.drop 13).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  if p = «rabbi-eliezer-b-tzadok-unspecified» then decide ((paragraph4.drop 4).take 3 = ["אליעזר", "בר'", "צדוק"]) else
  false

theorem textualCase (u : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]) ∧
    (adultWoman true u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 72).take 8 = ["כיון", "שבא", "תחתון", "שוב", "אין", "משגיחין", "על", "עליון"]) ∧
    (adultWoman l true = adultWoman l false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WomanJudgedByTheLowerSign
