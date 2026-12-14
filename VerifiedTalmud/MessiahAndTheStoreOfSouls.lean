import VerifiedTalmud.Catalog
/-! 5a:9–11. The first flag marks that the store of souls is exhausted and the second that every other condition is met. Rabbi Yose says the son of David does not come before the souls are exhausted. The first flag marks a world in which people die and the second a man who dies childless. The Gemara objects to Reish Lakish (named only by abbreviation and left unnamed here): levirate law presupposes death, so it would have been written even without the sin. -/
namespace Talmud.MessiahAndTheStoreOfSouls
open Catalog

def paragraph9 : List String := ["והאמר", "ר\"ל", "מאי", "דכתיב", "(בראשית", "ה,", "א)", "זה", "ספר", "תולדות", "אדם", "וגו'", "וכי", "ספר", "היה", "לו", "לאדם", "הראשון", "מלמד", "שהראה", "לו", "הקב\"ה", "לאדם", "הראשון", "דור", "דור", "ודורשיו", "דור", "דור", "וחכמיו", "דור", "דור", "ופרנסיו", "כיון", "שהגיע", "לדורו", "של", "ר\"ע", "שמח", "בתורתו", "ונתעצב", "במיתתו", "אמר", "(תהלים", "קלט,", "יז)", "ולי", "מה", "יקרו", "רעיך", "אל", "[וגו']"]
def paragraph10 : List String := ["וא\"ר", "יוסי", "אין", "בן", "דוד", "בא", "עד", "שיכלו", "נשמות", "שבגוף", "שנאמר", "(ישעיהו", "נז,", "טז)", "[כי", "לא", "לעולם", "אריב", "ולא", "לנצח", "אקצוף]", "כי", "רוח", "מלפני", "יעטוף", "ונשמות", "אני", "עשיתי"]
def paragraph11 : List String := ["לא", "תימא", "אנו", "לא", "באנו", "לעולם", "אלא", "כמי", "שלא", "באנו", "לעולם", "למימרא", "דאי", "לא", "חטאו", "לא", "הוו", "מייתי", "והכתיב", "פרשת", "יבמות", "ופרשת", "נחלות"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev sonOfDavidComes (soulsExhausted otherwiseReady : Bool) := soulsExhausted && otherwiseReady
abbrev levirateNeeded (deathExists childless : Bool) := deathExists && childless

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 53).take 4 = ["יוסי", "אין", "בן", "דוד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 54).take 8 = ["אין", "בן", "דוד", "בא", "עד", "שיכלו", "נשמות", "שבגוף"]) ∧
    (sonOfDavidComes false r = false ∧ sonOfDavidComes true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 98).take 5 = ["והכתיב", "פרשת", "יבמות", "ופרשת", "נחלות"]) ∧
    (levirateNeeded false c = false ∧ levirateNeeded true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MessiahAndTheStoreOfSouls
