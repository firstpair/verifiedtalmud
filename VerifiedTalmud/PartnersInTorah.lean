import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:16–17. A true flag marks support arranged before the study, as with Shimon the brother of Azarya. A false flag marks an offer made afterwards. Rav Dimi reports that the offer came at the end and that a heavenly voice rejected it. -/
namespace Talmud.PartnersInTorah
open Catalog

def paragraph16 : List String := ["מאי", "(שיר", "השירים", "ח,", "ז)", "בוז", "יבוזו", "לו", "אמר", "עולא", "לא", "כשמעון", "אחי", "עזריה", "ולא", "כר'", "יוחנן", "דבי", "נשיאה"]
def paragraph17 : List String := ["אלא", "כהלל", "ושבנא", "דכי", "אתא", "רב", "דימי", "אמר", "הלל", "ושבנא", "אחי", "הוו", "הלל", "עסק", "בתורה", "שבנא", "עבד", "עיסקא", "לסוף", "א\"ל", "תא", "נערוב", "וליפלוג", "יצתה", "בת", "קול", "ואמרה", "(שיר", "השירים", "ח,", "ז)", "אם", "יתן", "איש", "את", "כל", "הון", "ביתו", "וגו'"]

def words : List String := paragraph16 ++ paragraph17
abbrev shares (agreedBefore : Bool) := agreedBefore

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 1 = ["עולא"]) else
  if p = «shimon-brother-of-azariah» then decide ((words.drop 11).take 3 = ["כשמעון", "אחי", "עזריה"]) else
  if p = «hillel» then decide ((words.drop 31).take 2 = ["הלל", "עסק"]) else
  if p = «rav-dimi» then decide ((words.drop 25).take 1 = ["דימי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-of-the-nasis-house» then decide ((paragraph16.drop 15).take 4 = ["כר'", "יוחנן", "דבי", "נשיאה"]) else
  if p = «shevna-brother-of-hillel» then decide ((paragraph17.drop 8).take 3 = ["הלל", "ושבנא", "אחי"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rabbi-yohanan-of-the-nasis-house» = true ∧
     participant «shevna-brother-of-hillel» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «shimon-brother-of-azariah» = true ∧
     inPassage «hillel» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 10).take 4 = ["לא", "כשמעון", "אחי", "עזריה"] ∧
     (words.drop 19).take 3 = ["אלא", "כהלל", "ושבנא"]) ∧
    (shares b = false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (participant «rabbi-yohanan-of-the-nasis-house» = true ∧
     participant «shevna-brother-of-hillel» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «shimon-brother-of-azariah» = true ∧
     inPassage «hillel» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 31).take 11 = ["הלל", "עסק", "בתורה", "שבנא", "עבד", "עיסקא", "לסוף", "א\"ל", "תא", "נערוב", "וליפלוג"]) ∧
    (shares b = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PartnersInTorah
