import VerifiedTalmud.Catalog
/-! 30a:3, 30a:4–6, 30a:7, 30a:10–11. Record ḥalitza and marriage for the unrelated woman. A full union makes her the sister’s co-wife. A declaration alone leaves only ḥalitza. Treat the first teaching as retained once taught. A later, stronger prohibition may be placed first without deleting its predecessor. Apply Rav’s rule as transmitted by Rav Yehuda. A prohibition at the first fall to him survives the disappearance of that obstacle. Even if the third brother could act, subsequent availability cannot compensate for the first brother’s own initial disability. -/
namespace Talmud.TwoSistersAndAnOutsider
open Catalog

def paragraph3 : List String := ["מתני'", "שלשה", "אחים", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ואחד", "נשוי", "נכרית", "מת", "הנשוי", "נכרית", "וכנס", "אחד", "מבעלי", "אחיות", "את", "אשתו", "ומת", "הראשונה", "יוצאת", "משום", "אחות", "אשה", "ושניה", "משום", "צרתה", "עשה", "בה", "מאמר", "ומת", "נכרית", "חולצת", "ולא", "מתייבמת:"]
def paragraph4 : List String := ["גמ'", "הא", "תו", "למה", "לי", "היינו", "הך", "השתא", "ומה", "התם", "דאחות", "אשה", "הויא", "צרה", "לנכרית", "אמרת", "נכרית", "אסורה", "הכא", "דנכרית", "הויא", "צרה", "לאחות", "אשה", "לא", "כ\"ש"]
def paragraph5 : List String := ["תנא", "הך", "תנא", "ברישא", "והך", "חזיא", "להתירא", "ושריא", "והדר", "חזיא", "לאיסורא"]
def paragraph6 : List String := ["ואיידי", "דחביבה", "ליה", "אקדמה", "ומשנה", "לא", "זזה", "ממקומה:"]
def paragraph7 : List String := ["מתני׳", "שלשה", "אחין", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ואחד", "נשוי", "נכרית", "מת", "אחד", "מבעלי", "אחיות", "וכנס", "נשוי", "נכרית", "את", "אשתו", "ומתה", "אשתו", "של", "שני", "ואח\"כ", "מת", "נשוי", "נכרית", "הרי", "זו", "אסורה", "עליו", "עולמית", "הואיל", "ונאסרה", "עליו", "שעה", "אחת:"]
def paragraph10 : List String := ["הא", "נמי", "תנינא", "שני", "אחין", "נשואים", "שתי", "אחיות", "מת", "אחד", "מהם", "ואח\"כ", "מתה", "אשתו", "של", "שני", "הרי", "זו", "אסורה", "עליו", "עולמית", "הואיל", "ונאסרה", "עליו", "שעה", "אחת"]
def paragraph11 : List String := ["מהו", "דתימא", "התם", "הוא", "דאידחי", "לה", "מהאי", "ביתא", "לגמרי", "אבל", "הכא", "דלא", "אידחי", "לה", "מהאי", "ביתא", "לגמרי", "אימא", "מיגו", "דחזיא", "להאי", "נשוי", "נכרית", "חזיא", "נמי", "להאי", "קמ\"ל:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11
def context30ap8 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "יבמה", "שאין", "אני", "קורא", "בה", "בשעת", "נפילה", "(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "הרי", "היא", "כאשת", "אח", "שיש", "לה", "בנים", "ואסורה", "מאי", "קמ\"ל", "תנינא", "הרי", "זו", "אסורה", "עליו", "עולמית", "הואיל", "ונאסרה", "עליו", "שעה", "אחת"]
def outsider (joined declaration : Bool) := (!joined && declaration, !joined && !declaration)
def retained (early reconsidered : Bool) := early || reconsidered
def eligible (initial later : Bool) := initial && later
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context30ap8.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context30ap8.drop 4).take 4 = ["אמר", "רב", "כל", "יבמה"]) else
  false

theorem declaration  :
    ((words.drop 29).take 8 = ["עשה", "בה", "מאמר", "ומת", "נכרית", "חולצת", "ולא", "מתייבמת:"]) ∧
    (outsider true false = (false,false) ∧ outsider false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oldText  :
    ((words.drop 42).take 2 = ["היינו", "הך"] ∧
     (words.drop 71).take 3 = ["והדר", "חזיא", "לאיסורא"] ∧
     (words.drop 78).take 4 = ["ומשנה", "לא", "זזה", "ממקומה:"]) ∧
    (retained true false = true ∧ retained true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem initialBar  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 115).take 5 = ["הואיל", "ונאסרה", "עליו", "שעה", "אחת:"]) ∧
    (eligible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem thirdBrother (afterOther : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 123).take 5 = ["שני", "אחין", "נשואים", "שתי", "אחיות"] ∧
     (words.drop 164).take 5 = ["מיגו", "דחזיא", "להאי", "נשוי", "נכרית"]) ∧
    (eligible false afterOther = eligible false false) := by
  refine ⟨by decide, ?_⟩
  cases afterOther <;> decide

end Talmud.TwoSistersAndAnOutsider
