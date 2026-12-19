import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:1. In the severance gift to a departing servant, count bodily growth of mules as increase. Among the five goods tested, only money fails this reading. He allows money because it can fund trade but excludes mules. Both readings keep flock, grain and wine. The patronymic alone is used without selecting a generation. -/
namespace Talmud.WinepressAndSeveranceGifts
open Catalog

def words : List String := ["למר", "למעוטי", "כספים", "למר", "למעוטי", "פרדות"]

def context17ap16 : List String := ["האי", "מיבעי", "ליה", "לכדתניא", "יכול", "לא", "יהו", "מעניקין", "אלא", "מצאן", "גורן", "ויקב", "מנין", "לרבות", "כל", "דבר", "ת\"ל", "אשר", "ברכך", "יי'", "אלהיך", "א\"כ", "מה", "ת\"ל", "צאן", "גורן", "ויקב", "לומר", "לך", "מה", "צאן", "גורן", "ויקב", "מיוחדים", "שישנן", "בכלל", "ברכה", "אף", "כל", "שישנן", "בכלל", "ברכה", "יצאו", "כספים", "דברי", "ר'", "שמעון", "רבי", "אליעזר", "בן", "יעקב", "אומר", "יצאו", "פרדות"]
def context17ap17 : List String := ["ור'", "שמעון", "פרדות", "משבחן", "בגופייהו", "ורבי", "אליעזר", "בן", "יעקב", "כספים", "עביד", "בהו", "עיסקא"]
def context17ap18 : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "צאן", "הוה", "אמינא", "בעלי", "חיים", "אין", "גידולי", "קרקע", "לא", "כתב", "רחמנא", "גורן", "ואי", "כתב", "גורן", "הוה", "אמינא", "גידולי", "קרקע", "אין", "בעלי", "חיים", "לא", "כתב", "רחמנא", "צאן", "יקב", "למה", "לי"]
inductive Asset where
  | flock | grain | wine | money | mules
  deriving DecidableEq
def accepts (shimon : Bool) (a : Asset) :=
  if shimon then a != .money else a != .mules
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context17ap16.drop 42).take 5 = ["יצאו", "כספים", "דברי", "ר'", "שמעון"]) else
  if p = «eliezer-ben-yaakov-severance» then decide ((context17ap16.drop 47).take 7 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "יצאו", "פרדות"]) else
  false

theorem textualCase (a : Asset) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["למר", "למעוטי", "כספים"]) ∧
    (((context17ap17.drop 2).take 3 = ["פרדות", "משבחן", "בגופייהו"] ∧ (context17ap18.drop 30).take 3 = ["יקב", "למה", "לי"]) ∧ (accepts true a = false ↔ a = .money)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Asset) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «eliezer-ben-yaakov-severance» = true ∧
     (words.drop 3).take 3 = ["למר", "למעוטי", "פרדות"]) ∧
    (((context17ap17.drop 9).take 4 = ["כספים", "עביד", "בהו", "עיסקא"] ∧ (context17ap18.drop 30).take 3 = ["יקב", "למה", "לי"]) ∧ (accepts true a ≠ accepts false a ↔ a = .money ∨ a = .mules)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WinepressAndSeveranceGifts
