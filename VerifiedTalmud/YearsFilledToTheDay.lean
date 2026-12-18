import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:12–13. Each flag marks Nisan as against Tishrei. The baraita derives from Moses that the years of the righteous are filled to the day. Fifty days lie between the two festivals. The next proposal of five months is rejected as well. -/
namespace Talmud.YearsFilledToTheDay
open Catalog

def paragraph12 : List String := ["מ\"ד", "בניסן", "נולדו", "בניסן", "מתו", "מ\"ד", "בתשרי", "נולדו", "בתשרי", "מתו", "שנאמר", "(דברים", "לא,", "ב)", "ויאמר", "אליהם", "בן", "מאה", "ועשרים", "שנה", "אנכי", "היום", "שאין", "ת\"ל", "היום", "ומה", "ת\"ל", "היום", "היום", "מלאו", "ימי", "ושנותי", "ללמדך", "שהקב\"ה", "יושב", "וממלא", "שנותיהם", "של", "צדיקים", "מיום", "ליום", "מחדש", "לחדש", "שנאמר", "(שמות", "כג,", "כו)", "את", "מספר", "ימיך", "אמלא"]
def paragraph13 : List String := ["בפסח", "נולד", "יצחק", "מנלן", "כדכתיב", "(בראשית", "יח,", "יד)", "למועד", "אשוב", "אליך", "אימת", "קאי", "אילימא", "בפסח", "וקאמר", "ליה", "בעצרת", "בחמשין", "יומין", "מי", "קא", "ילדה", "אלא", "דקאי", "בעצרת", "וקאמר", "ליה", "בתשרי", "אכתי", "בחמשה", "ירחי", "מי", "קא", "ילדה", "אלא", "דקאי", "בחג", "וקאמר", "לה", "בניסן"]

def words : List String := paragraph12 ++ paragraph13
abbrev diedInBirthMonth (bornInNisan diedInNisan : Bool) := bornInNisan == diedInNisan

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 52).take 2 = ["נולד", "יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «moses» then decide ((paragraph12.drop 16).take 6 = ["בן", "מאה", "ועשרים", "שנה", "אנכי", "היום"]) else
  false

theorem textualCase (b d : Bool) :
    (participant «moses» = true) ∧
    ((inPassage «isaac» = true ∧
     (words.drop 1).take 4 = ["בניסן", "נולדו", "בניסן", "מתו"] ∧
     (words.drop 6).take 4 = ["בתשרי", "נולדו", "בתשרי", "מתו"]) ∧
    (diedInBirthMonth b d = true ↔ b = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (days months : Nat) :
    (participant «moses» = true) ∧
    ((inPassage «isaac» = true ∧
     (words.drop 69).take 5 = ["בחמשין", "יומין", "מי", "קא", "ילדה"]) ∧
    (days = 50 → months = 5 → days < 30 * months)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YearsFilledToTheDay
