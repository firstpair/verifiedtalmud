import VerifiedTalmud.Catalog
/-! 64b:4–7. The first flag marks the egg of an impure bird and the second that “bat ha-ya’anah” is written as two words. Ḥizkiya is read as the son of Rabbi Ḥiyya. The scribe separates the phrase into two words, so “daughter” stands for the egg. -/
namespace Talmud.EggOfAnImpureBird
open Catalog

def paragraph4 : List String := ["אמר", "חזקיה", "מנין", "לביצת", "טמאה", "שהיא", "אסורה", "מן", "התורה", "שנאמר", "(ויקרא", "יא,", "טז)", "ואת", "בת", "היענה", "וכי", "בת", "יש", "לה", "ליענה", "אלא", "איזו", "זו", "ביצה", "טמאה", "ודלמא", "היינו", "שמייהו", "לא", "סלקא", "דעתך", "דכתיב", "(איכה", "ד,", "ג)", "בת", "עמי", "לאכזר", "כיענים", "במדבר"]
def paragraph5 : List String := ["ולא", "והא", "כתיב", "(מיכה", "א,", "ח)", "אעשה", "מספד", "כתנים", "ואבל", "כבנות", "יענה", "כיענה", "זו", "שמתאבלת", "על", "בניה", "והא", "כתיב", "(ישעיהו", "יג,", "כא)", "ושכנו", "שם", "בנות", "יענה", "כיענה", "זו", "ששוכנת", "עם", "בניה"]
def paragraph6 : List String := ["והכתיב", "(ישעיהו", "מג,", "כ)", "תכבדני", "חית", "השדה", "תנים", "ובנות", "יענה", "ואי", "סלקא", "דעתך", "ביצה", "ביצה", "בת", "מימר", "שירה", "היא", "אלא", "כתיב", "היענה", "וכתיב", "בת", "היענה"]
def paragraph7 : List String := ["ושאני", "הכא", "דפסק", "ספרא", "לשתי", "תיבות", "ומדפסיק", "להו", "ספרא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev eggForbidden (impureBird twoWords : Bool) := impureBird && twoWords

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  false

theorem textualCase (i w : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 2).take 7 = ["מנין", "לביצת", "טמאה", "שהיא", "אסורה", "מן", "התורה"]) ∧
    (eggForbidden i w = true ↔ i = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 99).take 4 = ["דפסק", "ספרא", "לשתי", "תיבות"]) ∧
    (eggForbidden true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EggOfAnImpureBird
