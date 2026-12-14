import VerifiedTalmud.Catalog
/-! 38b:10–11. The flags mark Rabbi Akiva’s Torah and his death. Reish Lakish says Adam rejoiced at the first and grieved at the second. The model records only whom the statement concerns, not its content. -/
namespace Talmud.AdamShownTheGenerations
open Catalog

def paragraph10 : List String := ["והיינו", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(בראשית", "ה,", "א)", "זה", "ספר", "תולדות", "אדם", "מלמד", "שהראהו", "הקב\"ה", "דור", "דור", "ודורשיו", "דור", "דור", "וחכמיו", "כיון", "שהגיע", "לדורו", "של", "רבי", "עקיבא", "שמח", "בתורתו", "ונתעצב", "במיתתו", "אמר", "ולי", "מה", "יקרו", "רעיך", "אל"]
def paragraph11 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "אדם", "הראשון", "מין", "היה", "שנאמר", "(בראשית", "ג,", "ט)", "ויקרא", "ה'", "אלהים", "אל", "האדם", "ויאמר", "לו", "איכה", "אן", "נטה", "לבך", "רבי", "יצחק", "אמר", "מושך", "בערלתו", "היה", "כתיב", "הכא", "(הושע", "ו,", "ז)", "והמה", "כאדם", "עברו", "ברית", "וכתיב", "התם", "(בראשית", "ט,", "ט)", "את", "בריתי", "הפר"]

def words : List String := paragraph10 ++ paragraph11
abbrev rejoiced (torah death : Bool) := torah && !death
abbrev saidAbout (p : Person) : Option Person := if p = «rav» then some «adam» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 2 = ["רבי", "עקיבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 39).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 41).take 3 = ["אמר", "רב", "אדם"]) else
  if p = «adam» then decide ((words.drop 43).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 28).take 4 = ["שמח", "בתורתו", "ונתעצב", "במיתתו"]) ∧
    (rejoiced t d = true ↔ t = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 41).take 6 = ["אמר", "רב", "אדם", "הראשון", "מין", "היה"]) ∧
    (saidAbout «rav» = some «adam») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdamShownTheGenerations
