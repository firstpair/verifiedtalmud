import VerifiedTalmud.Catalog
/-! 136a:4–5. The flag records acts preparatory to circumcision, following Rabbi Eliezer. Rav Naḥumi bar Zekharya, his colleague, has no catalog entry. The second flag selects the dissenting view of Rabbi Yose son of Rabbi Yehuda and his colleague. -/
namespace Talmud.EighthMonthSlaughter
open Catalog

def paragraph4 : List String := ["אמר", "מר", "בריה", "דרבינא", "אנא", "ורב", "נחומי", "בר", "זכריה", "תרגימנא", "מימהיל", "הכי", "נמי", "מהלינן", "ליה", "לא", "נצרכה", "אלא", "למכשירי", "מילה", "ואליבא", "דרבי", "אליעזר"]
def paragraph5 : List String := ["אמר", "אביי", "כתנאי", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "אשר", "היא", "לכם", "לאכלה", "להביא", "בן", "שמנה", "שאין", "שחיטתו", "מטהרתו", "רבי", "יוסי", "ברבי", "יהודה", "ור'", "אלעזר", "בר\"ש", "אומרים", "שחיטתו", "מטהרתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev needed (preparation : Bool) := preparation
abbrev purifies (eighthMonth dissent : Bool) := !eighthMonth || dissent

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 1).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["דרבי", "אליעזר"]) else
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 44).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 15).take 5 = ["לא", "נצרכה", "אלא", "למכשירי", "מילה"]) ∧
    (needed p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 37).take 6 = ["להביא", "בן", "שמנה", "שאין", "שחיטתו", "מטהרתו"]) ∧
    (purifies true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EighthMonthSlaughter
