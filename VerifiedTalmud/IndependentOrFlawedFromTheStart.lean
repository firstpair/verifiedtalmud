import VerifiedTalmud.Catalog
/-! 88b:16–17, 88b:18–19. Use the test reported by Rabbi Elazar from Rabbi Oshaya on Rabbi Yehuda’s view. Either the extra species is separate or the defect dates to formation of the bundle. The upper knot plays the role of binding. Compare a previously sound arrangement made defective by later obstruction of an outside compartment. -/
namespace Talmud.IndependentOrFlawedFromTheStart
open Catalog

def paragraph16 : List String := ["והאיכא", "לולב", "דעיקרו", "מדברי", "תורה", "ופירושו", "מדברי", "סופרים", "ויש", "בו", "להוסיף", "ואם", "הוסיף", "גורע"]
def paragraph17 : List String := ["בלולב", "מאי", "סבירא", "לן", "אי", "סבירא", "לן", "דלולב", "אין", "צריך", "אגד", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "ואי", "סבירא", "לן", "דצריך", "אגד", "גרוע", "ועומד", "הוא"]
def paragraph18 : List String := ["והאיכא", "ציצית", "דעיקרו", "מדברי", "תורה", "ופירושו", "מדברי", "סופרים", "ויש", "בו", "להוסיף", "ואם", "הוסיף", "גורע"]
def paragraph19 : List String := ["בציצית", "מאי", "סבירא", "לן", "אי", "סבירא", "לן", "דקשר", "העליון", "לאו", "דאורייתא", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "ואי", "סבירא", "לן"]
def context88bp15 : List String := ["גמ׳", "אמר", "ר'", "אלעזר", "אמר", "ר'", "אושעיא", "אינו", "חייב", "אלא", "על", "דבר", "שעיקרו", "מדברי", "תורה", "ופירושו", "מדברי", "סופרים", "ויש", "בו", "להוסיף", "ואם", "הוסיף", "גורע", "ואין", "לנו", "אלא", "תפילין", "אליבא", "דרבי", "יהודה"]
def context89ap1 : List String := ["דקשר", "העליון", "דאורייתא", "גרוע", "ועומד"]
def context89ap2 : List String := ["אי", "הכי", "תפילין", "נמי", "אי", "עביד", "ארבעה", "בתי", "ואייתי", "אחרינא", "ואנח", "גבייהו", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "ואי", "עביד", "חמשה", "בתי", "גרוע", "ועומד", "הוא", "האמר", "ר'", "זירא", "בית", "חיצון", "שאינו", "רואה", "את", "האויר", "פסול:"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def harmsLater (soundBefore joined : Bool) := soundBefore && joined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context88bp15.drop 1).take 3 = ["אמר", "ר'", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((context88bp15.drop 4).take 3 = ["אמר", "ר'", "אושעיא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context88bp15.drop 28).take 3 = ["אליבא", "דרבי", "יהודה"]) else
  false

theorem species (binding : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context88bp15.drop 21).take 3 = ["ואם", "הוסיף", "גורע"] ∧
     (words.drop 0).take 2 = ["והאיכא", "לולב"] ∧
     (words.drop 25).take 6 = ["האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי"]) ∧
    (harmsLater (!binding) binding = false) := by
  refine ⟨by decide, ?_⟩
  cases binding <;> decide

theorem fringesAndBoxes (knot : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context89ap1.drop 0).take 5 = ["דקשר", "העליון", "דאורייתא", "גרוע", "ועומד"] ∧
     (context89ap2.drop 28).take 7 = ["בית", "חיצון", "שאינו", "רואה", "את", "האויר", "פסול:"] ∧
     (words.drop 39).take 2 = ["והאיכא", "ציצית"] ∧
     (words.drop 57).take 7 = ["אי", "סבירא", "לן", "דקשר", "העליון", "לאו", "דאורייתא"]) ∧
    (harmsLater (!knot) knot ≠ harmsLater true true) := by
  refine ⟨by decide, ?_⟩
  cases knot <;> decide

end Talmud.IndependentOrFlawedFromTheStart
