import VerifiedTalmud.Catalog
/-! 71a:5–6. A true flag records that it was held back and slaughtered on the festival. Rav Idi bar Avin, who answers, is unnamed because two sages bear the name. The first flag marks Ben Tema’s view; the second an offering left overnight, which he disqualifies. -/
namespace Talmud.FestivalOfferingOfTheFourteenth
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "יוסף", "חגיגת", "ארבעה", "עשר", "יוצא", "בה", "משום", "שמחה", "ואין", "יוצא", "בה", "משום", "חגיגה", "אמאי", "הא", "בעינן", "זביחה", "בשעת", "שמחה", "וליכא", "אמר", "רב", "אידי", "בר", "אבין", "שעיכב", "ושחטה"]
def paragraph6 : List String := ["אמר", "רב", "אשי", "הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "הא", "מתניתא", "מאן", "קתני", "לה", "בן", "תימא", "בן", "תימא", "הא", "פסלה", "לה", "בלינה", "ש\"מ"]

def words : List String := paragraph5 ++ paragraph6
abbrev joyFulfilled (slaughteredOnFestival : Bool) := slaughteredOnFestival
abbrev fit (benTemaView leftOvernight : Bool) := !(benTemaView && leftOvernight)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 2 = ["רב", "אשי"]) else
  if p = «yehudah-b-tema» then decide ((words.drop 44).take 3 = ["בן", "תימא", "בן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     (words.drop 27).take 2 = ["שעיכב", "ושחטה"]) ∧
    (joyFulfilled s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     (words.drop 46).take 6 = ["בן", "תימא", "הא", "פסלה", "לה", "בלינה"]) ∧
    (fit true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FestivalOfferingOfTheFourteenth
