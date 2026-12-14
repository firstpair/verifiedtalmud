import VerifiedTalmud.Catalog
/-! 41b:9–10. The flags mark the scapegoat and the tying of the strip. The goat to be slaughtered is positioned by its place of slaughter instead. Himself, his household, and the sons of Aaron, the priests. -/
namespace Talmud.CrimsonStripAndTheSecondConfession
open Catalog

def paragraph9 : List String := ["מתני׳", "קשר", "לשון", "של", "זהורית", "בראש", "שעיר", "המשתלח", "והעמידו", "כנגד", "בית", "שילוחו", "ולנשחט", "כנגד", "בית", "שחיטתו"]
def paragraph10 : List String := ["בא", "לו", "אצל", "פרו", "שניה", "וסומך", "שתי", "ידיו", "עליו", "ומתודה", "וכך", "היה", "אומר", "אנא", "השם", "(חטאתי", "עויתי", "ופשעתי)", "[ועויתי", "פשעתי", "חטאתי]", "לפניך", "אני", "וביתי", "ובני", "אהרן", "עם", "קדושך", "אנא", "השם", "כפר", "נא", "לעונות", "ולפשעים", "ולחטאים", "שעויתי", "ושפשעתי", "ושחטאתי", "לפניך", "אני", "וביתי", "ובני", "אהרן", "עם", "קדושך", "ככתוב", "בתורת", "משה", "עבדך", "(ויקרא", "טז,", "ל)", "כי", "ביום", "הזה", "יכפר", "עליכם", "לטהר", "אתכם", "מכל", "חטאתיכם", "לפני", "ה'", "תטהרו", "והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד"]

def words : List String := paragraph9 ++ paragraph10
abbrev markedHead (scapegoat strip : Bool) : Bool := scapegoat && strip
abbrev confessFor (self household priests : Nat) : Nat := self + household + priests

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 40).take 2 = ["ובני", "אהרן"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 1).take 7 = ["קשר", "לשון", "של", "זהורית", "בראש", "שעיר", "המשתלח"]) ∧
    (markedHead s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 37).take 5 = ["לפניך", "אני", "וביתי", "ובני", "אהרן"]) ∧
    (a = 1 → b = 1 → c = 1 → confessFor a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold confessFor
  omega

end Talmud.CrimsonStripAndTheSecondConfession
