import VerifiedTalmud.Catalog
/-! 55a:12, 55a:18. Rank the camps inward from Israel at zero to Levi at one and the innermost camp at two. The proposed intermediate zone shifts one rank with the two impurity tests. Abaye and Rava both return to the camp of Israel by different readings. Both use one verse for the entrance and one for the sides. In order, the pair counts a verse for the north and one excluding the remote sides. Rabbi Eliezer uses it for the former. -/
namespace Talmud.CampsAndTheSidesOfTheEntrance
open Catalog

def paragraph12 : List String := ["ואימא", "טהור", "מטומאת", "זב", "וטמא", "מטומאת", "מת", "ואיזה", "זה", "זה", "מחנה", "לויה"]
def paragraph18 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "ג,", "ב)", "ושחטו", "פתח", "אהל", "מועד", "(ויקרא", "ג,", "ח)", "ושחט", "אותו", "לפני", "אהל", "מועד", "(ויקרא", "ג,", "ח)", "ושחט", "אותו", "לפני", "אהל", "מועד"]
def context55ap13 : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "י,", "יג)", "ואכלתם", "אותה", "במקום", "קדוש", "אותה", "במקום", "קדוש", "ולא", "אחרת", "במקום", "קדוש", "אפקה", "למחנה", "לויה", "הדר", "כתיב", "במקום", "טהור", "אפקה", "למחנה", "ישראל"]
def context55ap14 : List String := ["רבא", "אמר", "אותה", "במקום", "קדוש", "ולא", "אחרת", "במקום", "קדוש", "אפקה", "לגמרי", "הדר", "כתב", "רחמנא", "תאכלו", "במקום", "טהור", "עיילא", "למחנה", "ישראל"]
def context55ap20 : List String := ["רבי", "אליעזר", "אומר", "לא", "נאמר", "הכתוב", "אלא", "להכשיר", "צפון", "שיכול", "והלא", "דין", "הוא", "ומה", "קדשים", "קלים", "שהוכשרו", "בכל", "הרוחות", "לא", "הוכשר", "מקומן", "אצל", "קדשי", "קדשים", "קדשי", "קדשים", "שלא", "הוכשרו", "אלא", "בצפון", "אינו", "דין", "שלא", "הוכשר", "מקומן", "אצל", "קדשים", "קלים", "ת\"ל", "אהל", "מועד"]
def context55ap11 : List String := ["אלא", "טהור", "מכלל", "שהוא", "טמא", "טהור", "מטומאת", "מצורע", "וטמא", "מטומאת", "זב", "ואיזה", "זה", "זה", "מחנה", "ישראל"]
def context55bp1 : List String := ["במאי", "קא", "מיפלגי", "תנא", "קמא", "סבר", "תלתא", "קראי", "כתיבי", "חד", "לגופיה", "דניבעי", "פתח", "אהל", "מועד", "וחד", "להכשיר", "צדדין", "וחד", "לפסול", "צידי", "צדדין", "וצפון", "לא", "איצטריך", "קרא"]
def context55bp2 : List String := ["ור'", "אליעזר", "סבר", "חד", "לגופיה", "דניבעי", "פתח", "אהל", "מועד", "וחד", "להכשיר", "צפון", "וחד", "להכשיר", "צדדין", "וצידי", "צדדין", "לא", "איצטריך", "קרא"]
def words : List String := paragraph12 ++ paragraph18

def assignments (needNorth : Bool) : Nat × Nat := if needNorth then (1, 0) else (0, 1)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context55ap13.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context55ap14.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context55ap20.drop 1).take 1 = ["אליעזר"]) else
  false

theorem twoIntermediateZones (c : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context55ap11.drop 13).take 3 = ["זה", "מחנה", "ישראל"] ∧
     (words.drop 1).take 6 = ["טהור", "מטומאת", "זב", "וטמא", "מטומאת", "מת"] ∧
     (words.drop 9).take 3 = ["זה", "מחנה", "לויה"]) ∧
    ((0 ≤ c ∧ c < 1 ↔ c = 0) ∧ (1 ≤ c ∧ c < 2 ↔ c = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem threeVerses (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context55bp1.drop 18).take 4 = ["וחד", "לפסול", "צידי", "צדדין"] ∧
     (context55bp2.drop 9).take 3 = ["וחד", "להכשיר", "צפון"] ∧
     (words.drop 18).take 3 = ["פתח", "אהל", "מועד"] ∧
     (words.drop 26).take 3 = ["לפני", "אהל", "מועד"] ∧
     (words.drop 34).take 3 = ["לפני", "אהל", "מועד"]) ∧
    (2 + (assignments n).1 + (assignments n).2 = 3 ∧ assignments n ≠ assignments (!n)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CampsAndTheSidesOfTheEntrance
