import VerifiedTalmud.Catalog
/-! 21b:5, 21b:6–7, 21b:8, 21b:13. For creeping animals the answer singles out carrying. Given transmission by touch, a test accepting either route would include this case regardless of the missing route. Record three candidate grounds for exclusion. A wild animal defeats the fat test and a bird defeats the nerve test. Both still require slaughter, leaving the proposed distinction for fish and grasshoppers intact. Use Abaye’s textile reading of mixed kinds. For animals, the explicit term restores precisely the cases lost by excluding those subject to the wool rule. Rabbi Zeira distinguishes the warning for the creeping animal from a warning for blood in Rav’s ruling transmitted by Rav Yehuda. With enough consumed under the cited measure, only the former warning supports lashes here. At insufficient quantity, the warning by itself does not suffice. -/
namespace Talmud.CarryingAndOtherBloodTests
open Catalog

def paragraph5 : List String := ["אמר", "מר", "יצאו", "שרצים", "שאין", "בהן", "טומאה", "ולא", "שרץ", "מטמא", "במגע", "במשא", "לא", "מטמא"]
def paragraph6 : List String := ["אמר", "מר", "יצא", "דם", "דגים", "ודם", "חגבים", "שכולן", "היתר", "מאי", "כולו", "היתר", "אילימא", "דחלבו", "מותר", "הרי", "חיה", "דחלבה", "מותר", "ודמה", "אסור", "ואלא", "משום", "דלית", "בהו", "איסור", "גיד", "הנשה", "והרי", "עוף", "דלית", "ביה", "איסור", "גיד", "הנשה", "ודמו", "אסור"]
def paragraph7 : List String := ["אלא", "מאי", "כולו", "היתר", "דלא", "בעי", "שחיטה"]
def paragraph8 : List String := ["אמר", "מר", "מה", "עוף", "שאין", "בו", "כלאים", "אף", "בהמה", "תלמוד", "לומר", "בהמה"]
def paragraph13 : List String := ["חדא", "דהיינו", "רישא", "ועוד", "תנא", "מלאו", "נמי", "קא", "ממעט", "ליה", "דקתני", "יצא", "דם", "שרצים", "שאין", "בהן", "טומאה", "חמורה"]
def context21bp10 : List String := ["אלא", "אמר", "אביי", "שצימרו", "אין", "חייבין", "עליו", "משום", "כלאים"]
def context21bp11 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דם", "שרצים", "לוקין", "עליו", "בכזית", "מיתיבי", "דם", "הטחול", "דם", "הלב", "דם", "הכליות", "דם", "אברים", "הרי", "אלו", "בלא", "תעשה", "דם", "מהלכי", "שתים", "דם", "שרצים", "ורמשים", "אסור", "ואין", "חייבין", "עליו"]
def context21bp14 : List String := ["אמר", "רבי", "זירא", "התרו", "בו", "משום", "שרץ", "לוקה", "משום", "דם", "אינו", "לוקה"]
def context21bp12 : List String := ["מאי", "אין", "חייבין", "עליו", "כרת", "אלאו", "מחייב"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph13

def eitherMode (touch carry : Bool) := touch || carry
def exclusions (permittedFat noNerve noSlaughter : Bool) :=
  (permittedFat, noNerve, noSlaughter)
def broad (animal bird : Bool) := animal || bird
def narrow (animal bird wool : Bool) := (animal && !wool) || bird
def lashes (enough namedCreeper : Bool) := enough && namedCreeper

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context21bp10.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context21bp11.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context21bp11.drop 3).take 4 = ["אמר", "רב", "דם", "שרצים"]) else
  if p = «rav-zera» then decide ((context21bp14.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  false

theorem carrying (c : Bool) :
    ((words.drop 7).take 7 = ["ולא", "שרץ", "מטמא", "במגע", "במשא", "לא", "מטמא"]) ∧
    (eitherMode true c ≠ c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem counterexamples :
    ((words.drop 29).take 6 = ["הרי", "חיה", "דחלבה", "מותר", "ודמה", "אסור"] ∧
     (words.drop 42).take 9 = ["והרי", "עוף", "דלית", "ביה", "איסור", "גיד", "הנשה", "ודמו", "אסור"] ∧
     (words.drop 55).take 3 = ["דלא", "בעי", "שחיטה"]) ∧
    ((exclusions true false false).1 ≠ (exclusions true false false).2.2 ∧ (exclusions true true false).2.1 ≠ (exclusions true true false).2.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem cloth (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 60).take 10 = ["מה", "עוף", "שאין", "בו", "כלאים", "אף", "בהמה", "תלמוד", "לומר", "בהמה"]) ∧
    (broad true false ≠ narrow true false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem warning (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     (context21bp12.drop 0).take 7 = ["מאי", "אין", "חייבין", "עליו", "כרת", "אלאו", "מחייב"] ∧
     (context21bp14.drop 3).take 9 = ["התרו", "בו", "משום", "שרץ", "לוקה", "משום", "דם", "אינו", "לוקה"] ∧
     (words.drop 73).take 7 = ["ועוד", "תנא", "מלאו", "נמי", "קא", "ממעט", "ליה"] ∧
     (words.drop 81).take 7 = ["יצא", "דם", "שרצים", "שאין", "בהן", "טומאה", "חמורה"]) ∧
    (lashes e true ≠ lashes e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CarryingAndOtherBloodTests
