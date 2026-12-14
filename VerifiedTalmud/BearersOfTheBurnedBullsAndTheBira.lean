import VerifiedTalmud.Catalog
/-! 104b:1–2. Only once the fire has caught; having left the wall is not enough. The whole Temple is called bira; Rabbi Yoḥanan, cited by Rabbah bar bar Ḥana, says a specific place on the Temple Mount. -/
namespace Talmud.BearersOfTheBurnedBullsAndTheBira
open Catalog

def paragraph1 : List String := ["היו", "סובלין", "אותו", "במוטות", "יצאו", "הראשונים", "חוץ", "לחומת", "העזרה", "והאחרונים", "לא", "יצאו", "הראשונים", "מטמאין", "בגדים", "והאחרונים", "אינן", "מטמאין", "בגדים", "עד", "שיצאו", "יצאו", "אלו", "ואלו", "מטמאין", "בגדים", "רבי", "שמעון", "אומר", "אינן", "מטמאין", "עד", "שיוצת", "האור", "ברובן", "ניתך", "הבשר", "אין", "השורף", "מטמא", "בגדים:"]
def paragraph2 : List String := ["גמ׳", "מאי", "בירה", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מקום", "יש", "בהר", "הבית", "ובירה", "שמו", "ור\"ל", "אמר", "כל", "הבית", "כולו", "קרוי", "בירה", "שנאמר", "(דברי", "הימים", "א", "כט,", "יט)", "(ואל)", "הבירה", "אשר", "הכינותי"]

def words : List String := paragraph1 ++ paragraph2
abbrev bearersImpureShimon (exitedWall fireCaught : Bool) := exitedWall && fireCaught
abbrev calledBira (spotOnMount wholeTempleView : Bool) := spotOnMount || wholeTempleView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 1 = ["שמעון"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 45).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 58).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["רבי", "שמעון", "אומר", "אינן", "מטמאין", "עד", "שיוצת", "האור"]) ∧
    (bearersImpureShimon true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 60).take 5 = ["כל", "הבית", "כולו", "קרוי", "בירה"]) ∧
    (calledBira s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BearersOfTheBurnedBullsAndTheBira
