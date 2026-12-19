import VerifiedTalmud.Catalog
/-! 5b:2–3, 5b:4–5, 5b:6–8, 5b:16–17, 5b:18. Read not found alongside not seen. In the specified domain concealment cannot take one’s own leaven outside the prohibition. Abaye reverses the case order and Rava connects the qualification to the permission. Keep location distinct from responsibility for another’s leaven in the resulting test. Transfer the prohibition on concealment and the ownership qualification. In the absence of assumed liability, leaven belonging to another or to the sacred domain stays outside the ban in either location. Use Rava’s liability for replacement on loss. The first version invokes the special wording even for the view rejecting the general equivalence to property. Equivalence to property appears sufficient until the objection that an existing deposit is returned in kind. Record the apparent redundancy first, then the value of explicit wording if that inference fails. -/
namespace Talmud.LeavenFromHouseToBoundaries
open Catalog

def paragraph2 : List String := ["ת\"ר", "(שמות", "יב,", "יט)", "שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "(שמות", "יג,", "ז)", "לא", "יראה", "לך", "שאור", "[ולא", "יראה", "לך", "חמץ]", "בכל", "גבולך"]
def paragraph3 : List String := ["לפי", "שנא'", "לא", "יראה", "לך", "שאור", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "יכול", "יטמין", "ויקבל", "פקדונות", "מן", "הנכרי", "ת\"ל", "לא", "ימצא"]
def paragraph4 : List String := ["אין", "לי", "אלא", "בנכרי", "שלא", "כיבשתו", "ואין", "שרוי", "עמך", "בחצר", "נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר", "מנין", "ת\"ל", "לא", "ימצא", "בבתיכם"]
def paragraph5 : List String := ["אין", "לי", "אלא", "שבבתיכם", "בבורות", "בשיחין", "ובמערות", "מנין", "ת\"ל", "בכל", "גבולך"]
def paragraph6 : List String := ["ועדיין", "אני", "אומר", "בבתים", "עובר", "משום", "בל", "יראה", "ובל", "ימצא", "ובל", "יטמין", "ובל", "יקבל", "פקדונות", "מן", "הנכרי", "בגבולין", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "מניין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ושל", "זה", "בזה"]
def paragraph7 : List String := ["ת\"ל", "שאור", "שאור", "לגזרה", "שוה", "נאמר", "שאור", "בבתים", "שאור", "לא", "ימצא", "בבתיכם", "ונאמר", "שאור", "בגבולין", "לא", "יראה", "לך", "שאור", "מה", "שאור", "האמור", "בבתים", "עובר", "משום", "בל", "יראה", "ובל", "ימצא", "ובל", "יטמין", "ובל", "יקבל", "פקדונות", "מן", "הנכרי", "אף", "שאור", "האמור", "בגבולין", "עובר", "משום", "בל", "יראה", "ובל", "ימצא", "ובל", "יטמין", "ובל", "יקבל", "פקדונות", "מן", "הנכרי'"]
def paragraph8 : List String := ["ומה", "שאור", "האמור", "בגבולין", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "אף", "שאור", "האמור", "בבתים", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה:"]
def paragraph16 : List String := ["הניחא", "למאן", "דאמר", "דבר", "הגורם", "לממון", "כממון", "דמי", "אלא", "למאן", "דאמר", "לאו", "כממון", "דמי", "מאי", "איכא", "למימר"]
def paragraph17 : List String := ["שאני", "הכא", "דאמר", "לא", "ימצא"]
def paragraph18 : List String := ["איכא", "דאמרי", "הניחא", "למאן", "דאמר", "דבר", "הגורם", "לממון", "לאו", "כממון", "דמי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context5bp10 : List String := ["כלפי", "לייא", "אמר", "אביי", "איפוך"]
def context5bp11 : List String := ["רבא", "אמר", "לעולם", "לא", "תיפוך", "וארישא", "קאי", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "אין", "לי", "אלא", "בנכרי", "שלא", "כיבשתו", "ואין", "שרוי", "עמך", "בחצר", "נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר", "מנין", "ת\"ל", "לא", "ימצא"]
def context5bp14 : List String := ["לא", "קשיא", "הא", "דקביל", "עליה", "אחריות", "הא", "דלא", "קביל", "עליה", "אחריות"]
def context5bp15 : List String := ["כי", "הא", "דאמר", "להו", "רבא", "לבני", "מחוזא", "בעירו", "חמירא", "דבני", "חילא", "מבתייכו", "כיון", "דאילו", "מיגנב", "ואילו", "מיתביד", "ברשותייכו", "קאי", "ובעיתו", "לשלומי", "כדילכון", "דמי", "ואסור"]
def context6ap1 : List String := ["היינו", "דאיצטריך", "לא", "ימצא", "אלא", "למאן", "דאמר", "כממון", "דמי", "לא", "ימצא", "למה", "לי", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכי", "איתיה", "הדר", "בעיניה", "לאו", "ברשותיה", "קאי", "קמשמע", "לן"]
def covered (ours liable _hidden _house : Bool) := ours || liable
def reasoning (asProperty explicitFinding : Bool) := asProperty || explicitFinding
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context5bp10.drop 2).take 3 = ["אמר", "אביי", "איפוך"]) else
  if p = «rava» then decide ((context5bp11.drop 0).take 5 = ["רבא", "אמר", "לעולם", "לא", "תיפוך"]) else
  false

theorem concealment (hidden : Bool) :
    ((words.drop 4).take 6 = ["שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם"] ∧
     (words.drop 18).take 4 = ["לא", "יראה", "לך", "שאור"] ∧
     (words.drop 45).take 6 = ["יכול", "יטמין", "ויקבל", "פקדונות", "מן", "הנכרי"]) ∧
    (covered true false hidden true = true) := by
  refine ⟨by decide, ?_⟩
  cases hidden <;> decide

theorem extent (liable house : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 64).take 5 = ["נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר"] ∧
     (words.drop 78).take 4 = ["בבורות", "בשיחין", "ובמערות", "מנין"]) ∧
    (((context5bp14.drop 2).take 9 = ["הא", "דקביל", "עליה", "אחריות", "הא", "דלא", "קביל", "עליה", "אחריות"]) ∧ (covered false liable false house = liable)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases liable <;> cases house <;> decide

theorem transfer (ours liable hidden house : Bool) :
    ((words.drop 114).take 10 = ["מניין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ושל", "זה", "בזה"] ∧
     (words.drop 125).take 4 = ["שאור", "שאור", "לגזרה", "שוה"] ∧
     (words.drop 177).take 4 = ["ומה", "שאור", "האמור", "בגבולין"]) ∧
    (((context5bp14.drop 2).take 9 = ["הא", "דקביל", "עליה", "אחריות", "הא", "דלא", "קביל", "עליה", "אחריות"]) ∧ (covered ours liable hidden true = covered ours liable hidden false ∧ covered false false hidden house = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ours <;> cases liable <;> cases hidden <;> cases house <;> decide

theorem firstVersion (equivalent : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 210).take 5 = ["דבר", "הגורם", "לממון", "כממון", "דמי"] ∧
     (words.drop 224).take 5 = ["שאני", "הכא", "דאמר", "לא", "ימצא"]) ∧
    (((context5bp15.drop 19).take 5 = ["ובעיתו", "לשלומי", "כדילכון", "דמי", "ואסור"]) ∧ (reasoning equivalent true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases equivalent <;> decide

theorem secondVersion  :
    ((words.drop 229).take 11 = ["איכא", "דאמרי", "הניחא", "למאן", "דאמר", "דבר", "הגורם", "לממון", "לאו", "כממון", "דמי"]) ∧
    (((context6ap1.drop 17).take 5 = ["הואיל", "וכי", "איתיה", "הדר", "בעיניה"]) ∧ (reasoning true false = true ∧ reasoning false false = false ∧ reasoning false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenFromHouseToBoundaries
