import VerifiedTalmud.Catalog
/-! 31a:17–18. The flag says the Shabbat is the second one of Hanukkah. On the first Shabbat the haftara is Zechariah’s lamps, on the second Solomon’s lamps. 1 stands for “And it shall come to pass from one New Moon to another”, 2 for Jonathan’s “Tomorrow is the New Moon”, 0 for no special haftara. On a Shabbat New Moon the first is read; when it falls on Sunday, the day before reads Jonathan’s words. -/
namespace Talmud.LampsOfZechariahAndSolomonAndTomorrowIsTheNewMoon
open Catalog

def paragraph17 : List String := ["בחנוכה", "בנשיאים", "ומפטירין", "(זכריה", "ב,", "יד)", "בנרות", "דזכריה", "ואי", "מיקלעי", "שתי", "שבתות", "קמייתא", "בנרות", "דזכריה", "בתרייתא", "(מלכים", "א", "ז,", "מ)", "בנרות", "שלמה"]
def paragraph18 : List String := ["בפורים", "(שמות", "יז,", "ח)", "ויבא", "עמלק", "בראשי", "חדשים", "(במדבר", "כח,", "יא)", "ובראשי", "חדשיכם", "ראש", "חדש", "שחל", "להיות", "בשבת", "מפטירין", "(ישעיהו", "סו)", "והיה", "מדי", "חדש", "בחדשו", "חל", "להיות", "באחד", "בשבת", "מאתמול", "מפטירין", "(שמואל", "א", "כ)", "ויאמר", "לו", "יהונתן", "מחר", "חדש"]

def words : List String := paragraph17 ++ paragraph18
abbrev lampsOf (secondShabbat : Bool) : Person := if secondShabbat then «king-solomon» else «zechariah»
abbrev newMoonHaftara (onShabbat onSunday : Bool) : Nat := if onShabbat then 1 else if onSunday then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 6).take 2 = ["בנרות", "דזכריה"]) else
  if p = «king-solomon» then decide ((words.drop 20).take 2 = ["בנרות", "שלמה"]) else
  if p = «jonathan1» then decide ((words.drop 57).take 2 = ["לו", "יהונתן"]) else
  false

theorem textualCase  :
    (inPassage «zechariah» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «jonathan1» = true ∧
     (words.drop 12).take 3 = ["קמייתא", "בנרות", "דזכריה"]) ∧
    (lampsOf false = «zechariah» ∧ lampsOf true = «king-solomon») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zechariah» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «jonathan1» = true ∧
     (words.drop 47).take 6 = ["חל", "להיות", "באחד", "בשבת", "מאתמול", "מפטירין"]) ∧
    (newMoonHaftara false true = 2 ∧ newMoonHaftara true false = 1 ∧ newMoonHaftara true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LampsOfZechariahAndSolomonAndTomorrowIsTheNewMoon
