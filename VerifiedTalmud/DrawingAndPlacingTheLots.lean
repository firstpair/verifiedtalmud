import VerifiedTalmud.Catalog
/-! 40a:1, 40a:2, 40a:15. In the dispute between Rabbi Yannai and Rabbi Yoḥanan over Rabbi Yehuda’s view, first read the omitted action as drawing the lot. Hold the other requirements fixed. On the stricter account distinguish an omitted placement after drawing from failure to draw. In this account the former alone is dispensable. Under Rabbi Yehuda test survival to application of the other goat’s blood and under Rabbi Shimon to confession. Given this ordering, exactly the intermediate interval distinguishes them. -/
namespace Talmud.DrawingAndPlacingTheLots
open Catalog

def paragraph1 : List String := ["אלא", "להך", "לישנא", "דאמרת", "פליגי", "בשלמא", "למאן", "דאמר", "לא", "מעכבא", "הא", "מני", "ר'", "יהודה", "היא"]
def paragraph2 : List String := ["אלא", "למ\"ד", "מעכבא", "הא", "מני", "תני", "מצוה", "להניח"]
def paragraph15 : List String := ["ואזדו", "לטעמייהו", "דתניא"]
def context39bp14 : List String := ["אמר", "ר'", "ינאי", "עליית", "גורל", "מתוך", "קלפי", "מעכבת", "הנחה", "אינה", "מעכבת", "ורבי", "יוחנן", "אמר", "אף", "עלייה", "אינה", "מעכבת"]
def context40ap13 : List String := ["אלא", "הא", "מני", "רבי", "שמעון", "היא", "דאמר", "הגרלה", "לא", "מעכבא"]
def context39bp19 : List String := ["מיתיבי", "מצוה", "להגריל", "ואם", "לא", "הגריל", "כשר"]
def context39bp20 : List String := ["בשלמא", "להך", "לישנא", "דאמרת", "אליבא", "דרבי", "יהודה", "כולי", "עלמא", "לא", "פליגי", "דלא", "מעכבא", "הא", "מני", "רבי", "יהודה", "היא"]
def context40bp1 : List String := ["(ויקרא", "טז,", "י)", "יעמד", "חי", "לפני", "ה'", "לכפר", "עליו", "עד", "מתי", "יהיה", "זקוק", "לעמוד", "חי", "עד", "שעת", "מתן", "דמו", "של", "חבירו", "דברי", "רבי", "יהודה", "רבי", "שמעון", "אומר", "עד", "שעת", "וידוי", "דברים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph15

def valid (essential drew : Bool) := !essential || drew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context39bp14.drop 2).take 1 = ["ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context39bp14.drop 12).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["יהודה", "היא"]) else
  if p = «shimon-bar-yochai» then decide ((context40ap13.drop 3).take 3 = ["רבי", "שמעון", "היא"]) else
  false

theorem readingRabbiYehuda (d : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context39bp19.drop 1).take 6 = ["מצוה", "להגריל", "ואם", "לא", "הגריל", "כשר"] ∧
     (context39bp20.drop 13).take 5 = ["הא", "מני", "רבי", "יהודה", "היא"] ∧
     (words.drop 1).take 4 = ["להך", "לישנא", "דאמרת", "פליגי"]) ∧
    (valid true d ≠ valid false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem readAsPlacement (drawn placed : Bool) :
    ((context39bp19.drop 1).take 6 = ["מצוה", "להגריל", "ואם", "לא", "הגריל", "כשר"] ∧
     (words.drop 20).take 3 = ["תני", "מצוה", "להניח"]) ∧
    (valid true drawn ≠ valid false placed ↔ drawn = false) := by
  refine ⟨by decide, ?_⟩
  cases drawn <;> cases placed <;> decide

theorem differentEndpoints (blood confession last : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context40bp1.drop 15).take 6 = ["עד", "שעת", "מתן", "דמו", "של", "חבירו"] ∧
     (context40bp1.drop 27).take 4 = ["עד", "שעת", "וידוי", "דברים"] ∧
     (words.drop 23).take 3 = ["ואזדו", "לטעמייהו", "דתניא"]) ∧
    (blood ≤ confession → (blood ≤ last ∧ ¬ confession ≤ last ↔ blood ≤ last ∧ last < confession)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DrawingAndPlacingTheLots
