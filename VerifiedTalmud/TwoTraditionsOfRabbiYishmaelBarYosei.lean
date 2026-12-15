import VerifiedTalmud.Catalog
/-! 16a:16–17. The initial consecration sanctified for its time and for the future. The first flag is a tradition that the city was walled since Joshua; the second that the first sanctity persists. Even if the city has no wall now but had one before, it counts as walled; one of the two conflicting traditions may be his rather than his brother Rabbi Yishmael bar Yosei’s. The first flag is a wall now; the second a wall before. -/
namespace Talmud.TwoTraditionsOfRabbiYishmaelBarYosei
open Catalog

def paragraph16 : List String := ["ולא", "אלו", "בלבד", "אלא", "כל", "שתעלה", "בידך", "מסורת", "מאבותיך", "שמוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "כל", "מצות", "אלו", "נוהגות", "בה", "מפני", "שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "קשיא", "דר'", "ישמעאל", "בר", "יוסי", "אדרבי", "ישמעאל", "בר", "יוסי"]
def paragraph17 : List String := ["איבעית", "אימא", "תרי", "תנאי", "אליבא", "דר'", "ישמעאל", "בר", "יוסי", "איבעית", "אימא", "חדא", "מינייהו", "ר'", "אלעזר", "בר", "יוסי", "אמרה", "דתניא", "ר'", "אלעזר", "בר", "יוסי", "אומר", "(ויקרא", "כה,", "ל)", "אשר", "לוא", "חומה", "אע\"פ", "שאין", "לו", "עכשיו", "והיה", "לו", "קודם", "לכן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev mitzvotApply (walledFromJoshua sanctityPersists : Bool) : Bool := walledFromJoshua && sanctityPersists
abbrev walledCity (wallNow wallBefore : Bool) : Bool := wallNow || wallBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 29).take 4 = ["דר'", "ישמעאל", "בר", "יוסי"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 51).take 3 = ["אלעזר", "בר", "יוסי"]) else
  if p = «joshua» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "נון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 21).take 7 = ["שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (mitzvotApply true true = true ∧ mitzvotApply false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 68).take 5 = ["שאין", "לו", "עכשיו", "והיה", "לו"]) ∧
    (walledCity false true = true ∧ walledCity false false = false ∧ walledCity true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoTraditionsOfRabbiYishmaelBarYosei
